module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace FourierLowerBound

/-- The ordinary (one-sided) averaging polynomial used in the spectral proof. -/
noncomputable def averagingPolynomial (h : ℕ) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range h, z ^ j) / (h : ℂ)

theorem averagingPolynomial_at_one (h : ℕ) (hh : 0 < h) :
    averagingPolynomial h 1 = 1 := by
  simp [averagingPolynomial, Nat.ne_of_gt hh]

/-- A convex average of powers is contractive on the closed unit disk. -/
theorem averagingPolynomial_norm_le_one (h : ℕ) (hh : 0 < h)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖averagingPolynomial h z‖ ≤ 1 := by
  have hsum : ‖∑ j ∈ Finset.range h, z ^ j‖ ≤ (h : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range h, z ^ j‖ ≤ ∑ j ∈ Finset.range h, ‖z ^ j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range h, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) hz
      _ = (h : ℝ) := by simp
  have hhreal : (0 : ℝ) < h := by exact_mod_cast hh
  simpa [averagingPolynomial, norm_div] using
    (div_le_one hhreal).mpr hsum

end FourierLowerBound
