module

public import FourierLowerBound.TouchCount

@[expose] public section

/-!
# Weighted row transport in the physical circuit

The row impulse at a terminal is propagated backwards, keeping a separate
real coefficient for each path length. A gate acts on rows by its transpose
and increases the length on precisely its two active coordinates. The total
absolute mass with weight (1/√2)^d at degree d contracts. At a fixed cutoff
the last layer of coefficients is completely discarded on each full pass
when every wire is touched. Thus the sum of the absolute masses at that
length over *all* passes is bounded, without introducing a walk hypothesis.
-/
namespace FourierLowerBound.Circuit
noncomputable section
variable {ι : Type*} [DecidableEq ι]

abbrev Signal (ι : Type*) := ℕ → ι → ℝ

/-- A row times a delayed plane rotation. -/
def back (g : GivensGate ι) (x : Signal ι) : Signal ι := fun d i =>
  if i = g.first ∨ i = g.second then
    match d with
    | 0 => 0
    | t+1 => g.inverse.apply (x t) i
  else x d i

/-- Right multiplication by the whole phase-tagged word in physical order. -/
def pass (gs : List (GivensGate ι)) (x : Signal ι) : Signal ι := gs.foldr back x

theorem pass_congr (gs : List (GivensGate ι)) (x y : Signal ι) (d : ℕ) (i : ι)
    (hprev : ∀ t < d, x t = y t) (hs : x d i = y d i ∨ i ∈ touchedCoordinates gs) :
    pass gs x d i = pass gs y d i := by
  induction gs generalizing i d with
  | nil => exact hs.resolve_right (by simp [touchedCoordinates])
  | cons g gs ih =>
    change back g (pass gs x) d i = back g (pass gs y) d i
    by_cases h : i = g.first ∨ i = g.second
    · cases d with
      | zero => simp [back, h]
      | succ d =>
        have ht : pass gs x d = pass gs y d := by
          funext j
          exact ih d j (fun t hl => hprev t (Nat.lt_succ_of_lt hl))
            (Or.inl (congrFun (hprev d (Nat.lt_succ_self d)) j))
        simp [back, h, ht]
    · simp only [back, ite_eq_right h]
      apply ih d i hprev
      simpa [touchedCoordinates, (not_or.mp h).1, (not_or.mp h).2] using hs

def r : ℝ := 1 / Real.sqrt 2
theorem r_pos : 0 < r := by unfold r; positivity

def live (g : GivensGate ι) (x : Signal ι) (d : ℕ) : ℝ :=
  |x d g.first| + |x d g.second|

omit [DecidableEq ι] in
private theorem trig_norm (a : ℝ) : |Real.cos a| + |Real.sin a| ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_abs (Real.cos a), sq_abs (Real.sin a), Real.sin_sq_add_cos_sq a,
    sq_nonneg (|Real.cos a| - |Real.sin a|)]

theorem live_back (g : GivensGate ι) (x : Signal ι) (d : ℕ) :
    r * live g (back g x) (d+1) ≤ live g x d := by
  rw [r, one_div, inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (trig_norm g.angle)
    (by unfold live; positivity))
  simp only [live, back, GivensGate.inverse, GivensGate.apply, g.distinct, g.distinct.symm,
    or_true, true_or, ↓reduceIte, Real.cos_neg, Real.sin_neg, neg_neg]
  apply le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  simp only [abs_mul, abs_neg]
  exact le_of_eq (by ring)

variable [Fintype ι]
def mass (x : Signal ι) (d : ℕ) : ℝ := ∑ i, |x d i|

def cost (ℓ : ℕ) (x : Signal ι) : ℝ :=
  ∑ d ∈ Finset.range (ℓ+1), r^d * mass x d

private theorem mass_back (g : GivensGate ι) (x : Signal ι) (d : ℕ) :
    mass (back g x) d + live g x d = mass x d + live g (back g x) d := by
  have split (y : Signal ι) :
      live g y d = ∑ i : ι, if i = g.first ∨ i = g.second then |y d i| else 0 := by
    have hs (i : ι) :
        (if i = g.first ∨ i = g.second then |y d i| else 0) =
        (if i = g.first then |y d i| else 0) + (if i = g.second then |y d i| else 0) := by
      by_cases h : i = g.first
      · subst i; simp [g.distinct]
      · simp [h]
    simp_rw [hs]
    simp [Finset.sum_add_distrib, live]
  rw [split, split, mass, mass, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = g.first ∨ i = g.second
  · simp only [ite_eq_left h, add_comm]
  · simp [back, h]

private theorem cost_back_aux (g : GivensGate ι) (x : Signal ι) (ℓ : ℕ) :
    cost ℓ (back g x) + r^ℓ * live g x ℓ ≤ cost ℓ x := by
  induction ℓ with
  | zero =>
    have hz : live g (back g x) 0 = 0 := by simp [live, back]
    simpa [cost, hz] using le_of_eq (mass_back g x 0)
  | succ ℓ ih =>
    have ht := mul_le_mul_of_nonneg_left (live_back g x ℓ) (pow_nonneg r_pos.le ℓ)
    have he := congrArg ((r^(ℓ+1)) * ·) (mass_back g x (ℓ+1))
    simp only [cost] at ih ⊢
    rw [Finset.sum_range_succ _ (ℓ+1), Finset.sum_range_succ _ (ℓ+1)]
    rw [pow_succ]
    rw [pow_succ] at he
    linarith only [ht, he, ih]

theorem cost_pass (gs : List (GivensGate ι)) (x : Signal ι) (ℓ : ℕ) :
    cost ℓ (pass gs x) ≤ cost ℓ x := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    apply le_trans _ ih
    exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg r_pos.le ℓ)
      (show 0 ≤ live g (pass gs x) ℓ by unfold live; positivity))).trans
        (cost_back_aux g (pass gs x) ℓ)

theorem cost_pass_touched (gs : List (GivensGate ι))
    (htouch : ∀ i, i ∈ touchedCoordinates gs) (x : Signal ι) (ℓ : ℕ) :
    cost ℓ (pass gs x) + r^ℓ * mass x ℓ ≤ cost ℓ x := by
  let y : Signal ι := fun d => if d = ℓ then 0 else x d
  have he : cost ℓ (pass gs x) = cost ℓ (pass gs y) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    have hv : pass gs x d = pass gs y d := by
      funext i
      apply pass_congr _ _ _ _ _ _ (Or.inr (htouch i))
      intro t h
      simp [y, (lt_of_lt_of_le h hd').ne]
    simp [mass, hv]
  rw [he]
  apply le_trans (add_le_add_left (cost_pass gs y ℓ) _)
  have hlow : ∑ t ∈ Finset.range ℓ, r^t * mass y t =
      ∑ t ∈ Finset.range ℓ, r^t * mass x t := by
    apply Finset.sum_congr rfl
    intro t h
    simp [mass, y, (Finset.mem_range.mp h).ne]
  rw [cost, cost, Finset.sum_range_succ, Finset.sum_range_succ, hlow]
  simp [mass, y]

/-- Row i of the coefficients of the p-th power, by the direct tagged
physical recurrence. The degree starts at zero before the first pass. -/
def rowPower (gs : List (GivensGate ι)) (i : ι) : ℕ → Signal ι
  | 0 => fun d j => if d = 0 ∧ j = i then 1 else 0
  | p+1 => pass gs (rowPower gs i p)

theorem cost_initial (gs : List (GivensGate ι)) (i : ι) (ℓ : ℕ) :
    cost ℓ (rowPower gs i 0) = 1 := by
  rw [cost, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))]
  · simp [mass, rowPower, apply_ite (abs : ℝ → ℝ)]
  · intro d _ hd
    simp [mass, rowPower, hd]

/-- The traversals share a weighted absolute-mass budget. -/
theorem mass_telescope (gs : List (GivensGate ι))
    (htouch : ∀ i, i ∈ touchedCoordinates gs) (i : ι) (ℓ P : ℕ) :
    (∑ p ∈ Finset.range P, r^ℓ * mass (rowPower gs i p) ℓ) +
      cost ℓ (rowPower gs i P) ≤ 1 := by
  induction P with
  | zero => simp [cost_initial]
  | succ p ih =>
    rw [Finset.sum_range_succ, rowPower]
    linarith only [cost_pass_touched gs htouch (rowPower gs i p) ℓ, ih]

theorem mass_bound (gs : List (GivensGate ι))
    (htouch : ∀ i, i ∈ touchedCoordinates gs) (i : ι) (ℓ P : ℕ) :
    (∑ p ∈ Finset.range P, mass (rowPower gs i p) ℓ) ≤ (Real.sqrt 2)^ℓ := by
  have hc : 0 ≤ cost ℓ (rowPower gs i P) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg r_pos.le _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hb := (le_add_of_nonneg_right hc).trans (mass_telescope gs htouch i ℓ P)
  rw [← Finset.mul_sum, r, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at hb
  exact hb

end
end FourierLowerBound.Circuit
