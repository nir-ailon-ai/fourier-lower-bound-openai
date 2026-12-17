module

public import FourierLowerBound.Comparison
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Integrating the two pointwise score estimates in §§6–8.
W is the density J/(2π), so the underlying measure is ordinary Lebesgue measure.
The negative estimate is needed only almost everywhere, allowing for poles. -/
namespace FourierLowerBound.V2
open Real Set MeasureTheory

noncomputable def arc : Measure ℝ := volume.restrict (Icc (-π) π)

noncomputable def tent (u : ℝ) : ℝ → ℝ :=
  (Icc (-u) u).indicator fun t => 1 - |t|/u

theorem tent_integrable (u : ℝ) : Integrable (tent u) arc := by
  have hc : Continuous (fun t : ℝ => 1 - |t| / u) := by fun_prop
  exact hc.integrableOn_Icc.indicator measurableSet_Icc

theorem tent_area {u : ℝ} (hu : 0 < u) (hu' : u ≤ π) :
    ∫ t, tent u t ∂arc = u := by
  have sub : Icc (-u) u ⊆ Icc (-π) π := Icc_subset_Icc (by linarith) hu'
  unfold arc tent
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right sub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -u ≤ u by linarith)]
  have hc : Continuous (fun t : ℝ => 1 - |t| / u) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-u) 0) (hc.intervalIntegrable 0 u)]
  have hleft : ∫ t in (-u)..0, 1 - |t|/u = ∫ t in (-u)..0, 1 - (-t)/u := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -u ≤ 0)] at ht
    simp only [abs_of_nonpos ht.2]
  have hright : ∫ t in (0:ℝ)..u, 1 - |t|/u = ∫ t in (0:ℝ)..u, 1 - t/u := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.le] at ht
    simp only [abs_of_nonneg ht.1]
  rw [hleft, hright, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_neg,
    integral_id, integral_id]
  · simp only [smul_eq_mul]
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The estimates still needed of the physical score and of the sine kernel.
These fields are mathematical hypotheses, not declarations of new axioms. -/
structure WindowBounds (k b α : ℝ) (W D : ℝ → ℝ) : Prop where
  continuous : Continuous W
  nonneg : ∀ t, 0 ≤ W t
  integrable : Integrable (fun t => W t * D t) arc
  high : ∀ t, |t| ≤ 1/(2*k) → 3*k/(8*π) ≤ W t
  moment₁ : (∫ t, |t| * W t ∂arc) ≤ π/k + π^2/(2*k^2)
  moment₂ : (∫ t, t^2 * W t ∂arc) ≤ π^4/(4*k^2)
  core : ∀ t, |t| ≤ sin α/(2*b) → 1 - 2*b*|t|/sin α ≤ D t
  outer : ∀ᵐ t ∂arc, -(2*(b-1)/(π-α) * |t| + 2*b/(π-α)^2 * t^2) ≤ D t

theorem average_lower {k b α : ℝ} {W D : ℝ → ℝ} (hd : Difficult k b α)
    (ha : 0 < α) (ha' : α ≤ π/4) (hr : 1 ≤ b) (hw : WindowBounds k b α W D) :
    3*k*sin α/(16*π*b)
      - 2*(b-1)/(π-α) * (π/k + π^2/(2*k^2))
      - 2*b/(π-α)^2 * (π^4/(4*k^2)) ≤ ∫ t, W t * D t ∂arc := by
  have hk : 0 < k := by linarith [hd.1]
  have hb : 0 < b := by linarith
  have hr' : 0 ≤ b-1 := by linarith
  have hp := pi_pos
  have hρ : 0 < π-α := by linarith
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha (by linarith)
  let u := sin α/(2*b)
  have hu : 0 < u := by unfold u; positivity
  have huk : u ≤ 1/(2*k) := by
    unfold u
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hd.2.2.2]
  have hup : u ≤ π := by
    apply huk.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hd.1, pi_gt_d2]
  let H := 3*k/(8*π)
  let A := 2*(b-1)/(π-α)
  let B := 2*b/(π-α)^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hI₁ : Integrable (fun t => |t| * W t) arc :=
    (continuous_abs.mul hw.continuous).integrableOn_Icc
  have hI₂ : Integrable (fun t => t^2 * W t) arc :=
    ((continuous_id'.pow 2).mul hw.continuous).integrableOn_Icc
  have horder : (fun t => H * tent u t) ≤ᵐ[arc] (fun t =>
       W t * D t + A * (|t| * W t) + B * (t^2 * W t)) := by
    filter_upwards [hw.outer] with t ht
    have hW := hw.nonneg t
    have hcost : 0 ≤ A * (|t| * W t) + B * (t^2 * W t) := by positivity
    change -(A * |t| + B * t^2) ≤ D t at ht
    by_cases h : t ∈ Icc (-u) u
    · rw [tent, indicator_of_mem h]
      have htu : |t| ≤ u := abs_le.mpr h
      have htri : 0 ≤ 1 - |t| / u := sub_nonneg.mpr ((div_le_one hu).mpr htu)
      have hcore : 1 - |t| / u ≤ D t := by
        have heq : |t| / u = 2*b*|t|/sin α := by unfold u; field_simp
        rw [heq]
        exact hw.core t htu
      have hpos := mul_le_mul (hw.high t (htu.trans huk)) hcore htri hW
      change H * (1 - |t| / u) ≤ _ at hpos
      linarith only [hpos, hcost]
    · rw [tent, indicator_of_notMem h]
      linarith only [mul_le_mul_of_nonneg_left ht hW]
  have harea := integral_mono_ae ((tent_integrable u).const_mul H)
    ((hw.integrable.add (hI₁.const_mul A)).add (hI₂.const_mul B)) horder
  simp only [Pi.add_apply] at harea
  rw [integral_const_mul, tent_area hu hup,
    integral_add (show Integrable (fun t => W t * D t + A * (|t| * W t)) arc from hw.integrable.add (hI₁.const_mul A)) (hI₂.const_mul B),
    integral_add hw.integrable (hI₁.const_mul A), integral_const_mul, integral_const_mul]
    at harea
  have heq : H * u = 3*k*sin α/(16*π*b) := by unfold H u; ring
  rw [heq] at harea
  unfold A B at harea
  have h₁ := mul_le_mul_of_nonneg_left hw.moment₁ hA
  have h₂ := mul_le_mul_of_nonneg_left hw.moment₂ hB
  unfold A at h₁
  unfold B at h₂
  linarith only [harea, h₁, h₂]

end FourierLowerBound.V2
