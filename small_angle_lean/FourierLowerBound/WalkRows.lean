module

public import FourierLowerBound.Walk
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Joint support and energy at one length

The energy proof is algebraic. When a step is added on the right, its marked
and unmarked source columns are orthogonal, so the mixed terms are zero at
each degree. This gives a finite alternative to integration over the seam.
-/
namespace FourierLowerBound.Walk
noncomputable section
open PowerSeries
open scoped Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The final cut of each wire, represented by an injection. -/
def readout (e : κ ↪ ι) : Matrix κ ι ℝ :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem compress (e : κ ↪ ι) (M : Matrix ι ι ℝ) (i j : κ) :
    (readout e * M * (readout e)ᵀ) i j = M (e i) (e j) := by
  simp [Matrix.mul_apply, readout, ite_mul, mul_ite]

omit [Fintype κ] in
theorem readout_mul (e : κ ↪ ι) :
    readout e * (readout e)ᵀ = 1 := by
  ext i j
  simpa [Matrix.one_apply, e.injective.eq_iff] using compress e 1 i j

variable (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)

omit [DecidableEq κ] in
theorem step_right (ℓ j : ℕ) :
    coeff (j + 1) (feedback A B C ^ (ℓ + 1)) =
      coeff (j + 1) (feedback A B C ^ ℓ) * A +
        coeff j (feedback A B C ^ ℓ) * (B * C) := by
  rw [pow_succ, feedback, mul_add, map_add, coeff_mul_C,
    ← (commute_X (PowerSeries.C (B * C))).eq, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C]

omit [DecidableEq κ] in
theorem too_many_seams (ℓ j : ℕ) (h : ℓ < j) :
    coeff j (feedback A B C ^ ℓ) = 0 := by
  induction ℓ generalizing j with
  | zero => simp [coeff_one, Nat.ne_of_gt h]
  | succ ℓ ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      have h' := Nat.lt_of_succ_lt_succ h
      rw [step, ih (j + 1) (Nat.lt_succ_of_lt h'), ih j h']
      simp

/-- Predecessors at exactly the specified length, including every seam count. -/
def reach (edges : ι → Finset ι) : ℕ → ι → Finset ι
  | 0, i => {i}
  | ℓ+1, i => (edges i).biUnion (reach edges ℓ)

omit [Fintype ι] in
theorem reach_card (edges : ι → Finset ι) (h : ∀ i, (edges i).card ≤ 2)
    (ℓ : ℕ) (i : ι) : (reach edges ℓ i).card ≤ 2 ^ ℓ := by
  induction ℓ generalizing i with
  | zero => simp [reach]
  | succ ℓ ih =>
    rw [reach, Nat.pow_succ, Nat.mul_comm (2 ^ ℓ)]
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => ih j)).trans
      (Nat.mul_le_mul_right _ (h i))

omit [DecidableEq κ] in
theorem outside_reach (edges : ι → Finset ι)
    (he : ∀ i j, j ∉ edges i → A i j = 0 ∧ (B * C) i j = 0)
    (ℓ p : ℕ) (i j : ι) (hj : j ∉ reach edges ℓ i) :
    coeff p (feedback A B C ^ ℓ) i j = 0 := by
  induction ℓ generalizing i p with
  | zero =>
    have hne : i ≠ j := fun h => hj (by simp [reach, h])
    by_cases h : p = 0 <;> simp [h, coeff_one, hne]
  | succ ℓ ih =>
    have sub (D : Matrix ι ι ℝ) (hd : ∀ k, k ∉ edges i → D i k = 0)
        (a : ℕ) : (D * coeff a (feedback A B C ^ ℓ)) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ edges i
      · have hkj : j ∉ reach edges ℓ k :=
          fun hm => hj (Finset.mem_biUnion.mpr ⟨k, hk, hm⟩)
        rw [ih a k hkj, mul_zero]
      · rw [hd k hk, zero_mul]
    have ha := sub A (fun k h => (he i k h).1)
    cases p with
    | zero =>
      rw [no_seam, pow_succ']
      simpa only [no_seam] using ha 0
    | succ p =>
      rw [step, Matrix.add_apply, ha, sub (B * C) (fun k h => (he i k h).2), zero_add]

theorem transfer_entry (e : κ ↪ ι) (hA : A * (readout e)ᵀ = 0)
    (ℓ p : ℕ) (i j : κ) :
    coeff ℓ (transfer A B (readout e) ^ p) i j =
    coeff p (feedback A B (readout e) ^ ℓ) (e i) (e j) := by
  rw [← coefficient_identity A B (readout e) (readout e)ᵀ hA (readout_mul e), compress]

/-- The joint support bound applies to all powers at once. -/
theorem joint_support (e : κ ↪ ι) (hA : A * (readout e)ᵀ = 0)
    (edges : ι → Finset ι) (hdeg : ∀ i, (edges i).card ≤ 2)
    (he : ∀ i j, j ∉ edges i → A i j = 0 ∧ (B * readout e) i j = 0)
    (ℓ : ℕ) (i : κ) :
    ∃ J : Finset κ, J.card ≤ 2 ^ ℓ ∧ ∀ (p : ℕ) (j : κ), j ∉ J →
      coeff ℓ (transfer A B (readout e) ^ p) i j = 0 := by
  let J := Finset.univ.filter (fun j : κ => e j ∈ reach edges ℓ (e i))
  refine ⟨J, ?_, ?_⟩
  · apply le_trans _ (reach_card edges hdeg ℓ (e i))
    exact Finset.card_le_card_of_injOn e
      (fun j hj => (Finset.mem_filter.mp hj).2) e.injective.injOn
  · intro p j hj
    rw [transfer_entry A B e hA]
    exact outside_reach A B (readout e) edges he ℓ p (e i) (e j)
      (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))


omit [DecidableEq ι] in
private theorem gram_split (A D U V : Matrix ι ι ℝ) (h : A * Dᵀ = 0) :
    (U * A + V * D) * (U * A + V * D)ᵀ =
      U * A * (U * A)ᵀ + V * D * (V * D)ᵀ := by
  have h₁ : U * A * (V * D)ᵀ = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, h,
      Matrix.zero_mul, Matrix.mul_zero]
  have h₂ : V * D * (U * A)ᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose h₁
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      h₁, h₂, zero_add, add_zero]

private theorem gram_total (A D U : Matrix ι ι ℝ) (h : A * Aᵀ + D * Dᵀ = 1) :
    U * A * (U * A)ᵀ + U * D * (U * D)ᵀ = U * Uᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc U A, Matrix.mul_assoc U D, ← Matrix.add_mul, ← Matrix.mul_add, h,
    Matrix.mul_one]

omit [DecidableEq κ] in
/-- The squared row energies, summed over all seam coefficients before
compression, are exactly one. In fact the off-diagonal Grams vanish too. -/
theorem feedback_energy
    (hAD : A * (B * C)ᵀ = 0) (hrow : A * Aᵀ + (B * C) * (B * C)ᵀ = 1)
    (ℓ : ℕ) : (∑ p ∈ Finset.range (ℓ+1),
      coeff p (feedback A B C ^ ℓ) * (coeff p (feedback A B C ^ ℓ))ᵀ) = 1 := by
  induction ℓ with
  | zero => simp [coeff_one]
  | succ ℓ ih =>
    let r := fun p => coeff p (feedback A B C ^ ℓ)
    let t := fun p => coeff p (feedback A B C ^ (ℓ+1))
    let u := fun p => (r p * A) * (r p * A)ᵀ
    let v := fun p => (r p * (B * C)) * (r p * (B * C))ᵀ
    have hsucc (p : ℕ) : t (p + 1) * (t (p + 1))ᵀ = u (p + 1) + v p := by
      unfold t
      rw [step_right]
      exact gram_split _ _ _ _ hAD
    have hz : t 0 * (t 0)ᵀ = u 0 := by
      simp only [t, u, r, no_seam]
      rw [pow_succ]
    have htop : u (ℓ+1) = 0 := by
      simp [u, r, too_many_seams A B C ℓ (ℓ+1) (Nat.lt_succ_self ℓ)]
    change (∑ p ∈ Finset.range (ℓ+1+1), t p * (t p)ᵀ) = 1
    rw [Finset.sum_range_succ', hz]
    simp_rw [hsucc]
    rw [Finset.sum_add_distrib, add_right_comm, ← Finset.sum_range_succ' u,
      Finset.sum_range_succ u, htop, add_zero, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ ih
    apply Finset.sum_congr rfl
    intro p _
    exact gram_total A (B * C) (r p) hrow

/-- Section 4.4, joint energy inequality for the real coefficient rows.
The hypothesis on A and B says that the open gate-output rows are orthonormal. -/
theorem joint_energy (e : κ ↪ ι) (hA : A * (readout e)ᵀ = 0)
    (hrow : A * Aᵀ + B * Bᵀ = 1) (ℓ : ℕ) (i : κ) :
    (∑ p ∈ Finset.range (ℓ+1), ∑ j : κ, (coeff ℓ (transfer A B (readout e) ^ p) i j)^2) ≤ 1 := by
  have hAD : A * (B * readout e)ᵀ = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hA, Matrix.zero_mul]
  have hrow' : A * Aᵀ + (B * readout e) * (B * readout e)ᵀ = 1 := by
    rw [Matrix.transpose_mul B, Matrix.mul_assoc B, ← Matrix.mul_assoc (readout e),
      readout_mul, Matrix.one_mul, hrow]
  have hg := congrArg (fun T : Matrix ι ι ℝ => T (e i) (e i))
    (feedback_energy A B (readout e) hAD hrow' ℓ)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hg
  apply le_trans _ (le_of_eq hg)
  apply Finset.sum_le_sum
  intro p _
  let f := fun j : ι => (coeff p (feedback A B (readout e) ^ ℓ) (e i) j)^2
  have hsub : (∑ j ∈ Finset.univ.image e, f j) ≤ ∑ j : ι, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image e.injective.injOn] at hsub
  simp only [transfer_entry A B e hA, pow_two]
  simpa only [f, pow_two] using hsub

end
end FourierLowerBound.Walk
