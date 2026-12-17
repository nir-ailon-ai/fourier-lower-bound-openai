module

public import FourierLowerBound.KernelSum
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! The centered sum for the sine kernel, expressed entirely over the reals.
The weight W is normalized for integration with respect to dt. -/

namespace FourierLowerBound.V2
open Real

noncomputable def W (k : ℕ) (t : ℝ) : ℝ :=
  (2 / (k : ℝ)) *
    ((∑ j ∈ Finset.range k, sin (π * j / k) * cos (((j : ℝ) - k/2)*t))^2 +
     (∑ j ∈ Finset.range k, sin (π * j / k) * sin (((j : ℝ) - k/2)*t))^2) / (2 * π)

theorem W_nonneg (k : ℕ) (t : ℝ) : 0 ≤ W k t := by
  unfold W
  positivity

theorem W_continuous (k : ℕ) : Continuous (W k) := by
  unfold W
  fun_prop

/-- Telescope cosine differences at half-integral multiples of π/k. -/
theorem sine_sum (k : ℕ) (hk : 0 < k) :
    sin (π/(2*k)) * (∑ j ∈ Finset.range k, sin (π * j / k)) = cos (π/(2*k)) := by
  let x := π/(2*k)
  let F := fun j : ℕ => cos (π * j / k - x)
  have step (j : ℕ) : 2 * sin x * sin (π * j / k) = F j - F (j+1) := by
    have e : π * ((↑(j+1) : ℝ)) / k - x = π * j / k + x := by
      unfold x
      push_cast
      ring
    unfold F
    rw [e, cos_sub, cos_add]
    ring
  have e : 2 * sin x * (∑ j ∈ Finset.range k, sin (π * j / k)) = F 0 - F k := by
    rw [Finset.mul_sum]
    simp_rw [step]
    exact Finset.sum_range_sub' F k
  have f0 : F 0 = cos x := by simp [F]
  have fk : F k = -cos x := by
    unfold F
    rw [mul_div_cancel_right₀ _ (by positivity : (k : ℝ) ≠ 0), cos_pi_sub]
  rw [f0, fk] at e
  change sin x * _ = cos x
  linarith

theorem sine_sum_lower (k : ℕ) (hk : 34 ≤ k) :
    127 / 200 * (k : ℝ) ≤ ∑ j ∈ Finset.range k, sin (π * j / k) := by
  have hk' : 34 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  let x := π / (2*k)
  have hx : 0 < x := by unfold x; positivity
  have hl : x ≤ 1/20 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    linarith [pi_lt_d2]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_gt_d2])
  apply le_of_mul_le_mul_left _ hs
  rw [show sin x * (∑ j ∈ Finset.range k, sin (π * j / k)) = cos x from
      sine_sum k (by omega)]
  calc
    _ ≤ x * (127/200 * (k : ℝ)) := by gcongr; exact sin_le hx.le
    _ = 127/400 * π := by unfold x; field_simp; ring
    _ ≤ 1 - x^2/2 := by
      have hsquare := pow_le_pow_left₀ hx.le hl 2
      linarith [pi_lt_d4]
    _ ≤ cos x := one_sub_sq_div_two_le_cos

private theorem central_cos (k j : ℕ) (hk : 0 < k) (hj : j < k)
    (t : ℝ) (ht : |t| ≤ 1 / (2 * (k : ℝ))) :
    31/32 ≤ cos (((j : ℝ) - k/2)*t) := by
  have hj' : (j : ℝ) < k := by exact_mod_cast hj
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  have h : |((j : ℝ) - k/2)*t| ≤ 1/4 := by
    rw [abs_mul]
    calc
      _ ≤ ((k : ℝ) / 2) * (1 / (2 * (k : ℝ))) :=
        mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ht (abs_nonneg _) (by positivity)
      _ = 1/4 := by field_simp; norm_num
  apply le_trans _ one_sub_sq_div_two_le_cos
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at e
  linarith

theorem W_height (k : ℕ) (hk : 34 ≤ k) (t : ℝ)
    (ht : |t| ≤ 1 / (2 * (k : ℝ))) :
    3 * (k : ℝ) / (8 * π) ≤ W k t := by
  have hk0 : 0 < k := by omega
  have hk' : 0 < (k : ℝ) := by positivity
  have h : 123/200 * (k : ℝ) ≤
      ∑ j ∈ Finset.range k, sin (π * j / k) * cos (((j : ℝ) - k/2)*t) := by
    calc
      _ ≤ (∑ j ∈ Finset.range k, sin (π * j / k)) * (31/32) := by
        linarith [sine_sum_lower k hk]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        apply mul_le_mul_of_nonneg_left (central_cos k j hk0 hj' t ht)
        exact sin_nonneg_of_nonneg_of_le_pi (by positivity)
          ((div_le_iff₀ hk').mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj'.le) pi_pos.le))
  unfold W
  calc
    _ ≤ 2 / (k : ℝ) * ((123 / 200 * (k : ℝ))^2 + 0) / (2 * π) := by
      field_simp
      norm_num
      linarith [sq_nonneg (k : ℝ)]
    _ ≤ _ := by
      gcongr
      exact sq_nonneg _

end FourierLowerBound.V2
