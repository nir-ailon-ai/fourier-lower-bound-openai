module

public import FourierLowerBound.Model
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The normalized Walsh matrix and the exact rotation group law for the
physical target in Model.lean. The proofs apply also to the width-two case.
-/
namespace FourierLowerBound

theorem walsh_symmetric (k : ℕ) (x y : WalshIndex k) :
    walshEntry k x y = walshEntry k y x := by
  simp only [walshEntry, Nat.mul_comm]

theorem walsh_sq (k : ℕ) (x y : WalshIndex k) :
    walshEntry k x y ^ 2 = 1 / (2 : ℝ) ^ k := by
  rw [walshEntry, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm,
      pow_mul]
  norm_num

private theorem bit_inner (a b : Fin 2) :
    (∑ v : Fin 2, (-1 : ℝ) ^ (a.val * v.val) * (-1 : ℝ) ^ (b.val * v.val)) =
      if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two]

/-- Factor the Walsh inner product into the independent binary coordinates. -/
theorem walsh_orthogonal (k : ℕ) (x y : WalshIndex k) :
    (∑ z, walshEntry k x z * walshEntry k y z) = if x = y then 1 else 0 := by
  let f := fun (i : Fin k) (v : Fin 2) =>
    (-1 : ℝ) ^ ((x i).val * v.val) * (-1 : ℝ) ^ ((y i).val * v.val)
  have hf (z : WalshIndex k) :
      walshEntry k x z * walshEntry k y z =
        (∏ i, f i (z i)) * ((2 : ℝ)^k)⁻¹ := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      walshEntry]
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_eq_mul_inv]
  simp_rw [hf]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (κ := fun _ : Fin k => Fin 2) f]
  simp only [f, bit_inner, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : (∀ i, x i = y i) ↔ x = y := funext_iff.symm
  simp only [he]
  by_cases h : x = y <;> simp [h]

theorem walsh_columns (k : ℕ) (x y : WalshIndex k) :
    (∑ z, walshEntry k z x * walshEntry k z y) = if x = y then 1 else 0 := by
  simp_rw [fun z => walsh_symmetric k z x, fun z => walsh_symmetric k z y]
  exact walsh_orthogonal k x y

private theorem walsh_rows_scaled (k : ℕ) (a b : ℝ) (x y : WalshIndex k) :
    (∑ z, (a * walshEntry k x z) * (b * walshEntry k y z)) =
      a * b * (if x = y then 1 else 0) := by
  simp_rw [mul_mul_mul_comm a _ b]
  rw [← Finset.mul_sum, walsh_orthogonal]

private theorem walsh_columns_scaled (k : ℕ) (a b : ℝ) (x y : WalshIndex k) :
    (∑ z, (a * walshEntry k z x) * (b * walshEntry k z y)) =
      a * b * (if x = y then 1 else 0) := by
  simp_rw [mul_mul_mul_comm a _ b]
  rw [← Finset.mul_sum, walsh_columns]

/-- Composition of two target maps, stated entry by entry. -/
theorem target_mul (k : ℕ) (α β : ℝ) (i j : PhysicalIndex k) :
    (∑ l, targetEntry k α i l * targetEntry k β l j) = targetEntry k (α + β) i j := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp only [targetEntry, walsh_rows_scaled, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Real.cos_add]
      by_cases h : x = y <;> simp [h]
      ring
    | inr y =>
      simp only [targetEntry, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sin_add]
      ring
  | inr x =>
    cases j with
    | inl y =>
      simp only [targetEntry, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sin_add]
      ring
    | inr y =>
      simp only [targetEntry, walsh_columns_scaled, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Real.cos_add]
      by_cases h : x = y <;> simp [h]
      ring

theorem target_transpose (k : ℕ) (α : ℝ) (i j : PhysicalIndex k) :
    targetEntry k α j i = targetEntry k (-α) i j := by
  cases i <;> cases j <;> simp [targetEntry, eq_comm]

theorem target_zero (k : ℕ) (i j : PhysicalIndex k) :
    targetEntry k 0 i j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [targetEntry]

theorem target_orthogonal (k : ℕ) (α : ℝ) (i j : PhysicalIndex k) :
    (∑ l, targetEntry k α i l * targetEntry k α j l) = if i = j then 1 else 0 := by
  simp_rw [fun l => target_transpose k α l j]
  rw [target_mul, add_neg_cancel, target_zero]

/-- The target in matrix notation. -/
noncomputable def targetMatrix (k : ℕ) (α : ℝ) :
    Matrix (PhysicalIndex k) (PhysicalIndex k) ℝ :=
  Matrix.of (targetEntry k α)

theorem targetMatrix_mul (k : ℕ) (α β : ℝ) :
    targetMatrix k α * targetMatrix k β = targetMatrix k (α + β) := by
  ext i j
  rw [Matrix.mul_apply]
  exact target_mul k α β i j

theorem targetMatrix_zero (k : ℕ) : targetMatrix k 0 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact target_zero k i j

theorem targetMatrix_transpose (k : ℕ) (α : ℝ) :
    Matrix.transpose (targetMatrix k α) = targetMatrix k (-α) := by
  ext i j
  exact target_transpose k α i j

/-- Integer repetitions of the very same target rotate by the sum of their angles. -/
theorem targetMatrix_pow (k : ℕ) (α : ℝ) (p : ℕ) :
    targetMatrix k α ^ p = targetMatrix k (p * α) := by
  induction p with
  | zero => simp [targetMatrix_zero]
  | succ p ih =>
    rw [pow_succ, ih, targetMatrix_mul, Nat.cast_succ, add_mul, one_mul]

end FourierLowerBound
