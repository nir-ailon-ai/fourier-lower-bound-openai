module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-!
# The two coefficient counts in the closed walk

The variables of the two formal series count different things. The variable of
`feedback` counts seams, whereas that of `transfer` counts steps. Matrix
multiplication is noncommutative. The proof splits a walk just after its first
seam (reading the matrix factors from the left). There is no convergence
hypothesis. If A is nilpotent, the transfer series terminates.
-/

namespace FourierLowerBound.Walk
open PowerSeries
noncomputable section
variable {R ι κ : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A + η B C. -/
def feedback (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) :
    PowerSeries (Matrix ι ι R) :=
  PowerSeries.C A + X * PowerSeries.C (B * C)

/-- z C (I-zA)⁻¹ B, specified by its coefficients at zero. -/
def transfer (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) :
    PowerSeries (Matrix κ κ R) :=
  X * PowerSeries.mk (fun a => C * A ^ a * B)

variable (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)

omit [DecidableEq κ] in
theorem step (ℓ j : ℕ) :
    coeff (j+1) (feedback A B C ^ (ℓ+1)) =
      A * coeff (j+1) (feedback A B C ^ ℓ) +
        B * C * coeff j (feedback A B C ^ ℓ) := by
  rw [pow_succ', feedback, add_mul, map_add, coeff_C_mul, mul_assoc, coeff_succ_X_mul,
    coeff_C_mul]

omit [DecidableEq κ] in
theorem no_seam (ℓ : ℕ) :
    coeff 0 (feedback A B C ^ ℓ) = A ^ ℓ := by
  simp [feedback, coeff_zero_eq_constantCoeff]

omit [DecidableEq κ] in
/-- Split the coefficient at the first marked factor in the matrix product. -/
theorem first_seam (F : Matrix ι κ R) (j ℓ : ℕ) (D : Matrix κ ι R) :
    D * coeff (j+1) (feedback A B C ^ (ℓ+1)) * F =
      ∑ p ∈ Finset.antidiagonal ℓ, (D * A ^ p.1 * B) *
        (C * coeff j (feedback A B C ^ p.2) * F) := by
  induction ℓ generalizing D with
  | zero =>
    rw [step]
    by_cases hj : j = 0 <;> simp [coeff_one, Matrix.mul_assoc, hj]
  | succ ℓ ih =>
    rw [step, Matrix.mul_add, Matrix.add_mul, Finset.Nat.sum_antidiagonal_succ]
    rw [← Matrix.mul_assoc D A, ih (D * A)]
    rw [add_comm]
    simp only [pow_zero, Matrix.mul_one, pow_succ' A, Matrix.mul_assoc]

/-- Paper, Section 4.3. In the intended application F = C*, the insertion
of an input on the final cuts. The two elementary relations suffice. -/
theorem coefficient_identity (F : Matrix ι κ R) (hA : A * F = 0) (hC : C * F = 1)
    (ℓ j : ℕ) :
    C * coeff j (feedback A B C ^ ℓ) * F = coeff ℓ (transfer A B C ^ j) := by
  induction j generalizing ℓ with
  | zero =>
    rw [no_seam, pow_zero, coeff_one]
    cases ℓ with
    | zero => simp [hC]
    | succ ℓ => simp [pow_succ A, Matrix.mul_assoc, hA]
  | succ j ih =>
    rw [pow_succ' (transfer A B C)]
    cases ℓ with
    | zero => simp [transfer, coeff_one, coeff_zero_eq_constantCoeff]
    | succ ℓ =>
      rw [first_seam, transfer, mul_assoc, coeff_succ_X_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [coeff_mk, ih p.2]
      rfl

end
end FourierLowerBound.Walk
