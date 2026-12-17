module

public import FourierLowerBound.Window

@[expose] public section

/-!
The first two moments in §8.2. The mass and first cosine moment suffice.
To estimate mean chord length we use the pointwise quadratic majorant
of a chord y, namely y ≤ r/2 + y²/(2r), with r = π/k.
-/
namespace FourierLowerBound.V2
open Real Set MeasureTheory

/-- The square of arc length is bounded by π²/4 times the squared chord. -/
theorem arc_sq_le {t : ℝ} (ht : |t| ≤ π) :
    t^2 ≤ (π^2/2) * (1 - cos t) := by
  have h := Real.cos_le_one_sub_mul_cos_sq ht
  have hp := Real.pi_pos
  have h' : 2 / π ^ 2 * t ^ 2 ≤ 1 - cos t := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h'
  linarith

/-- The cubic discrepancy between arc and chord is bounded by half
the square of the chord throughout the integration interval. -/
theorem arc_le_chord {t : ℝ} (ht : |t| ≤ π) :
    |t| ≤ 2 * sin (|t| / 2) + (1 - cos t) := by
  have hπ : π^2 / 2 ≤ 6 := by
    have hhi : π ≤ 22/7 := by linarith [pi_lt_d4]
    nlinarith [pi_pos]
  have hs : t^2 ≤ 6 * (1 - cos t) :=
    (arc_sq_le ht).trans (mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr (cos_le_one t)))
  have hth : |t| ≤ 4 := by linarith [pi_lt_d4]
  have hcube : |t|^3 ≤ 4 * t^2 := by
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hth (sq_nonneg _)
  linarith only [hs, hcube, sin_ge_sub_cube (show 0 ≤ |t| / 2 by positivity)]

theorem arc_linear_majorant {t r : ℝ} (ht : |t| ≤ π) (hr : 0 < r) :
    |t| ≤ r/2 + (1 + 1/r) * (1 - cos t) := by
  have hy : (2 * sin (|t|/2)) ^ 2 = 2 * (1 - cos t) := by
    rw [mul_pow, sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), cos_abs]
    ring
  apply (arc_le_chord ht).trans
  field_simp
  nlinarith only [hy, sq_nonneg (2 * sin (|t| / 2) - r)]

/-- The sine kernel normalized as a density with respect to Lebesgue
measure satisfies both moment bounds as soon as its first two Fourier
coefficients are known. -/
theorem kernel_moments {k : ℝ} {W : ℝ → ℝ} (hk : 0 < k)
    (hc : Continuous W) (hn : ∀ t, 0 ≤ W t)
    (h₀ : (∫ t, W t ∂arc) = 1)
    (h₁ : (∫ t, cos t * W t ∂arc) = cos (π/k)) :
    (∫ t, |t| * W t ∂arc) ≤ π/k + π^2/(2*k^2) ∧
    (∫ t, t^2 * W t ∂arc) ≤ π^4/(4*k^2) := by
  have hi : Integrable W arc := hc.integrableOn_Icc
  have hiCos : Integrable (fun t => cos t * W t) arc :=
    (continuous_cos.mul hc).integrableOn_Icc
  have hiAbs : Integrable (fun t => |t| * W t) arc :=
    (continuous_abs.mul hc).integrableOn_Icc
  have hiSq : Integrable (fun t => t ^ 2 * W t) arc :=
    ((continuous_id'.pow 2).mul hc).integrableOn_Icc
  have hat : ∀ᵐ t ∂arc, |t| ≤ π := by
    unfold arc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.mpr ht
  have hiD : Integrable (fun t => W t - cos t * W t) arc := hi.sub hiCos
  have bound : (∫ t, W t - cos t * W t ∂arc) ≤ (π/k)^2 / 2 := by
    rw [integral_sub hi hiCos, h₀, h₁]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := π/k)]
  have hr : 0 < π/k := by positivity
  constructor
  · let r := π/k
    have horder : (fun t => |t| * W t) ≤ᵐ[arc]
        (fun t => r/2 * W t + (1 + 1/r) * (W t - cos t * W t)) := by
      filter_upwards [hat] with t ht
      linarith only [mul_le_mul_of_nonneg_right (arc_linear_majorant ht (show 0 < r from hr)) (hn t)]
    have h := integral_mono_ae hiAbs
      ((hi.const_mul (r/2)).add (hiD.const_mul (1 + 1/r))) horder
    simp only [Pi.add_apply] at h
    rw [integral_add (hi.const_mul (r/2)) (hiD.const_mul (1 + 1/r)),
      integral_const_mul, h₀, integral_const_mul] at h
    apply h.trans
    calc
      _ ≤ r/2 * 1 + (1 + 1/r) * ((π/k)^2 / 2) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by unfold r; positivity))
      _ = _ := by unfold r; field_simp; ring
  · have horder : (fun t => t ^ 2 * W t) ≤ᵐ[arc]
        (fun t => (π^2/2) * (W t - cos t * W t)) := by
      filter_upwards [hat] with t ht
      linarith only [mul_le_mul_of_nonneg_right (arc_sq_le ht) (hn t)]
    have h := integral_mono_ae hiSq (hiD.const_mul (π^2/2)) horder
    rw [integral_const_mul] at h
    apply h.trans
    calc
      _ ≤ π^2/2 * ((π/k)^2 / 2) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by ring

end FourierLowerBound.V2
