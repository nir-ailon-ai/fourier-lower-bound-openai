module

public import FourierLowerBound.CircuitMode
public import FourierLowerBound.Perturb

@[expose] public section

/-! The exact degree range of the tagged signal and its evaluation at a complex phase. -/

namespace FourierLowerBound.Circuit
noncomputable section
variable {ι : Type*} [DecidableEq ι]

theorem pass_zero (gs : List (GivensGate ι)) : pass gs (0 : Signal ι) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change back g (pass gs 0) = 0
    rw [ih]
    funext d i
    cases d <;> simp [back, GivensGate.apply]

theorem rowPower_below (gs : List (GivensGate ι)) (htouch : ∀ i, i ∈ touchedCoordinates gs)
    (i : ι) (p d : ℕ) (hd : d < p) (j : ι) : rowPower gs i p d j = 0 := by
  induction p generalizing d j with
  | zero => omega
  | succ p ih =>
    rw [rowPower]
    have hlow (t : ℕ) (ht : t < d) : rowPower gs i p t = (0 : Signal ι) t :=
      funext (fun l => ih t (by omega) l)
    rw [pass_congr gs _ 0 d j hlow (Or.inr (htouch j)), pass_zero]
    rfl

/-- The signal is zero after the indicated degree. -/
def EndsAt (x : Signal ι) (D : ℕ) : Prop :=
  ∀ d, D < d → ∀ j, x d j = 0

theorem ends_pass (gs : List (GivensGate ι)) (x : Signal ι) (D : ℕ)
    (hx : EndsAt x D) : EndsAt (pass gs x) (gs.length + D) := by
  induction gs with
  | nil => simpa [pass] using hx
  | cons g gs ih =>
    intro d hd j
    rw [List.length_cons] at hd
    change back g (pass gs x) d j = 0
    cases d with
    | zero => omega
    | succ d =>
      have hlow := ih d (by omega)
      have hhigh := ih (d+1) (by omega)
      simp [back, GivensGate.apply, hlow, hhigh]

theorem ends_power (gs : List (GivensGate ι)) (i : ι) (p : ℕ) :
    EndsAt (rowPower gs i p) (gs.length*p) := by
  induction p with
  | zero =>
    intro d hd j
    simp [rowPower, show d ≠ 0 by omega]
  | succ p ih =>
    rw [rowPower, Nat.mul_succ, Nat.add_comm]
    exact ends_pass gs _ _ ih

theorem rowPower_above (gs : List (GivensGate ι)) (i : ι) (p d : ℕ)
    (hd : gs.length * p < d) (j : ι) : rowPower gs i p d j = 0 :=
  ends_power gs i p d hd j

def evalRow (z : ℂ) (D : ℕ) (x : Signal ι) (i : ι) : ℂ :=
  ∑ d ∈ Finset.range (D+1), z^d * (x d i : ℂ)

omit [DecidableEq ι] in
theorem evalRow_extend (z : ℂ) (D F : ℕ) (x : Signal ι)
    (hx : EndsAt x D) (h : D ≤ F) (i : ι) : evalRow z D x i = evalRow z F x i := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro d _ hd
  rw [hx d (by simp only [Finset.mem_range] at hd; omega) i, Complex.ofReal_zero, mul_zero]


open V2
variable [Fintype ι]

private theorem active_mul (t : ℝ) (g : GivensGate ι) (T : Matrix ι ι ℂ)
    (i j : ι) (hj : j = g.first ∨ j = g.second) :
    (T * delay g t * rotation g) i j =
    T i g.first * Complex.exp (Complex.I * t) * rotation g g.first j +
    T i g.second * Complex.exp (Complex.I * t) * rotation g g.second j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset
    (Finset.subset_univ ({g.first, g.second} : Finset ι))]
  · simp [g.distinct, delay, Matrix.mul_diagonal]
  · intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rcases hj with rfl|rfl <;> simp [rotation, Entropy.act, GivensGate.apply, hb.1, hb.2]

private theorem inactive_mul (t : ℝ) (g : GivensGate ι) (T : Matrix ι ι ℂ)
    (i j : ι) (hj : ¬(j = g.first ∨ j = g.second)) :
    (T * delay g t * rotation g) i j = T i j := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hj
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [rotation, Entropy.act, GivensGate.apply, h₁, h₂, delay, Matrix.mul_diagonal]
  · intro k _ hk
    simp [rotation, Entropy.act, GivensGate.apply, Ne.symm h₁, Ne.symm h₂, hk]

theorem eval_back (t : ℝ) (g : GivensGate ι) (T : Matrix ι ι ℂ)
    (x : Signal ι) (D : ℕ) (hx : EndsAt x D) (i : ι)
    (hi : ∀ j, T i j = evalRow (Complex.exp (Complex.I * t)) D x j) (j : ι) :
    (T * delay g t * rotation g) i j =
      evalRow (Complex.exp (Complex.I * t)) (D+1) (back g x) j := by
  by_cases hj : j = g.first ∨ j = g.second
  · rw [active_mul t g T i j hj, hi, hi, evalRow, evalRow, evalRow,
        Finset.sum_range_succ' _ (D+1), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [back, ite_eq_left hj, Complex.ofReal_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro d _
    rcases hj with rfl|rfl <;>
      simp [rotation, Entropy.act, GivensGate.inverse, GivensGate.apply, g.distinct,
        g.distinct.symm, pow_succ] <;> ring
  · rw [inactive_mul t g T i j hj, hi, evalRow_extend _ D (D+1) x hx (by omega)]
    simp only [evalRow, back, ite_eq_right hj]

theorem eval_pass (t : ℝ) (gs : List (GivensGate ι)) (T : Matrix ι ι ℂ)
    (x : Signal ι) (D : ℕ) (hx : EndsAt x D) (i : ι)
    (hi : ∀ j, T i j = evalRow (Complex.exp (Complex.I * t)) D x j) (j : ι) :
    (T * phasedWord t gs) i j =
      evalRow (Complex.exp (Complex.I * t)) (gs.length+D) (pass gs x) j := by
  induction gs generalizing j with
  | nil => simpa [phasedWord, pass] using hi j
  | cons g gs ih =>
    rw [phasedWord, ← Matrix.mul_assoc, ← Matrix.mul_assoc, List.length_cons,
      Nat.add_right_comm gs.length 1 D]
    exact eval_back t g _ _ _ (ends_pass gs x D hx) i ih j

/-- Evaluation of the full row polynomial agrees with the corresponding
matrix power of the tagged physical circuit at every phase. -/
theorem eval_power (gs : List (GivensGate ι)) (i : ι) (p : ℕ) (t : ℝ) (j : ι) :
    (∑ d ∈ Finset.range (gs.length*p + 1), Complex.exp (Complex.I * t)^d *
      (rowPower gs i p d j : ℂ)) = (phasedWord t gs ^ p) i j := by
  induction p generalizing j with
  | zero =>
    simp [rowPower, Matrix.one_apply, eq_comm, apply_ite Complex.ofReal]
  | succ p ih =>
    rw [pow_succ, Nat.mul_succ, Nat.add_comm (gs.length * p) gs.length, rowPower]
    exact (eval_pass t gs _ _ _ (ends_power gs i p) i (fun k => (ih k).symm) j).symm

end
end FourierLowerBound.Circuit
