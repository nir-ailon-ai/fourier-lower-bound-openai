module

public import FourierLowerBound.KernelSum
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Normalization and first Fourier coefficient of the sine kernel.
Both follow by telescoping sine differences over one complete period. -/
namespace FourierLowerBound.V2
open Real

private theorem grid_cos_sum (k : ℕ) (hk : 34 ≤ k) (d : ℝ) :
    ∑ j ∈ Finset.range k, cos (2 * (π * j / k) + d) = 0 := by
  have hk1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (0:ℝ) < k := by linarith
  let x := π / k
  have hx : 0 < sin x := sin_pos_of_pos_of_lt_pi (by unfold x; positivity)
    (by unfold x; exact div_lt_self pi_pos hk1)
  let F (j : ℕ) := sin (2 * (π * j / k) + d - x)
  have step (j : ℕ) : 2 * sin x * cos (2 * (π * j / k) + d) = F (j+1) - F j := by
    have e : 2 * (π * ((↑(j+1) : ℝ)) / k) + d - x = 2 * (π * j / k) + d + x := by
      unfold x; push_cast; ring
    unfold F
    rw [e, sin_add, sin_sub]
    ring
  apply mul_left_cancel₀ (show 2 * sin x ≠ 0 by positivity)
  rw [Finset.mul_sum, mul_zero]
  simp_rw [step]
  rw [Finset.sum_range_sub]
  have e : F k = F 0 := by
    unfold F
    rw [mul_div_cancel_right₀ _ hk0.ne', show 2 * π + d - x = d - x + 2 * π by ring, sin_add_two_pi]
    simp
  exact sub_eq_zero.mpr e

theorem sine_squares (k : ℕ) (hk : 34 ≤ k) :
    (∑ j ∈ Finset.range k, sin (π * j / k)^2) = (k : ℝ) / 2 := by
  have h := grid_cos_sum k hk 0
  simp only [add_zero] at h
  simp_rw [sin_sq_eq_half_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, h, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

theorem kernelCoeff_first (k : ℕ) (hk : 34 ≤ k) :
    kernelCoeff k (k-1) = Real.cos (Real.pi / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let x := π / k
  let f (j : ℕ) := sin (π * j / k) * sin (π * (((k-1 : ℕ) : ℝ) - j) / k)
  have step (j : ℕ) : f j = cos x / 2 - cos (2 * (π * j / k) + x) / 2 := by
    have arg : π * (((k-1 : ℕ) : ℝ) - j) / k = π - (π*j/k + x) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
      unfold x; field_simp; ring
    unfold f
    rw [arg, sin_pi_sub, show 2 * (π * j / k) + x = (π*j/k + x) + (π*j/k) by ring]
    have he := Real.cos_sub (π*j/k + x) (π*j/k)
    rw [add_sub_cancel_left] at he
    rw [cos_add]
    linarith
  have hsum : ∑ j ∈ Finset.range (k-1), f j = ∑ j ∈ Finset.range k, f j := by
    have h := Finset.sum_range_succ f (k-1)
    rw [Nat.sub_add_cancel hk1, show f (k-1) = 0 by simp [f], add_zero] at h
    exact h.symm
  change 2 / (k : ℝ) * (∑ j ∈ Finset.range (k-1), f j) = cos x
  rw [hsum]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, grid_cos_sum k hk x, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

end FourierLowerBound.V2
