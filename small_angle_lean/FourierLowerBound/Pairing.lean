module

public import FourierLowerBound.Window
public import FourierLowerBound.KernelSum

@[expose] public section

/-! Integration of the finite cosine expansion of the sine kernel. -/
namespace FourierLowerBound.V2
open Real MeasureTheory Set

noncomputable def cosineMoment (D : ℝ → ℝ) (l : ℕ) : ℝ :=
  (∫ t, cos ((l : ℝ) * t) * D t ∂arc) / (2*π)

def Expansion (k : ℕ) (w : ℝ → ℝ) : Prop :=
  ∀ t, w t = (1 + 2 * ∑ u ∈ Finset.Ico 2 k,
    kernelCoeff k u * cos (((k:ℝ) - u) * t)) / (2*π)

/-- No convergence issue arises in this pairing. It involves only k−2 harmonics. -/
theorem pair_expansion {k : ℕ} {w D : ℝ → ℝ} (hw : Expansion k w)
    (hi : Integrable D arc) :
    ∫ t, w t * D t ∂arc = (∫ t, D t ∂arc) / (2*π) +
      2 * ∑ u ∈ Finset.Ico 2 k, kernelCoeff k u * cosineMoment D (k-u) := by
  let f (u : ℕ) (t : ℝ) := kernelCoeff k u * (cos (((k-u:ℕ):ℝ)*t) * D t)
  have hf (u : ℕ) (_ : u ∈ Finset.Ico 2 k) : Integrable (f u) arc := by
    apply Integrable.const_mul
    apply hi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    exact Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; apply abs_cos_le_one
  have he (t : ℝ) : w t * D t =
      (D t + 2 * ∑ u ∈ Finset.Ico 2 k, f u t)/(2*π) := by
    rw [hw, div_mul_eq_mul_div, add_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 3
    apply Finset.sum_congr rfl
    intro u hu
    unfold f
    rw [Nat.cast_sub (Finset.mem_Ico.mp hu).2.le, mul_assoc]
  simp_rw [he]
  rw [integral_div, integral_add hi ((integrable_finsetSum _ hf).const_mul 2),
      integral_const_mul, integral_finsetSum _ hf, add_div, mul_div_assoc,
      Finset.sum_div]
  simp only [f, integral_const_mul, cosineMoment, mul_div_assoc]

theorem integral_cos_nat (l : ℕ) :
    ∫ t, cos ((l:ℝ)*t) ∂arc = if l = 0 then 2*π else 0 := by
  unfold arc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  split_ifs with h
  · simp [h, intervalIntegral.integral_const]
    ring
  · have h' : (l : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left cos h', integral_cos]
    simp [mul_neg, sin_nat_mul_pi]

theorem cosine_first (l : ℕ) (hl : 0 < l) :
    cosineMoment cos l = if l = 1 then (1/2 : ℝ) else 0 := by
  let f (a : ℕ) (t : ℝ) := cos ((a : ℝ) * t)
  have hf (a : ℕ) : Integrable (f a) arc :=
    (show Continuous (f a) by unfold f; fun_prop).integrableOn_Icc
  have he (t : ℝ) : cos ((l:ℝ)*t) * cos t = (f (l-1) t + f (l+1) t) / 2 := by
    unfold f
    rw [Nat.cast_sub hl, Nat.cast_add, Nat.cast_one, sub_mul, add_mul, one_mul]
    linarith only [two_mul_cos_mul_cos (l*t) t]
  unfold cosineMoment
  simp_rw [he]
  rw [integral_div, integral_add (hf _) (hf _)]
  unfold f
  rw [integral_cos_nat, integral_cos_nat]
  have hp := pi_pos
  by_cases h : l = 1
  · subst l
    norm_num
    field_simp
  · have h' : l-1 ≠ 0 := by omega
    simp [h, h']

theorem expansion_mass {k : ℕ} {w : ℝ → ℝ} (hw : Expansion k w) :
    ∫ t, w t ∂arc = 1 := by
  have hI : Integrable (fun _ : ℝ => (1:ℝ)) arc := continuous_const.integrableOn_Icc
  have h := pair_expansion hw hI
  have h0 : ∫ _t, (1:ℝ) ∂arc = 2*π := by simpa using integral_cos_nat 0
  have hz : (∑ u ∈ Finset.Ico 2 k, kernelCoeff k u * cosineMoment (fun _ => 1) (k-u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu' : k-u ≠ 0 := by have := Finset.mem_Ico.mp hu; omega
    simp [cosineMoment, integral_cos_nat, hu']
  simpa only [mul_one, h0, hz, mul_zero, add_zero,
    div_self (show 2*π ≠ 0 by positivity)] using h

theorem expansion_first {k : ℕ} {w : ℝ → ℝ} (hk : 34 ≤ k) (hw : Expansion k w) :
    ∫ t, cos t * w t ∂arc = kernelCoeff k (k-1) := by
  have hI : Integrable cos arc := continuous_cos.integrableOn_Icc
  have h := pair_expansion hw hI
  have h0 : ∫ t, cos t ∂arc = 0 := by simpa using integral_cos_nat 1
  have he : (∑ u ∈ Finset.Ico 2 k, kernelCoeff k u * cosineMoment cos (k-u)) =
      kernelCoeff k (k-1) * (1/2) := by
    rw [Finset.sum_eq_single_of_mem (k-1) (Finset.mem_Ico.mpr (by omega))]
    · rw [show k-(k-1)=1 by omega, cosine_first 1 (by decide), ite_eq_left rfl]
    · intro u hu hne
      have := Finset.mem_Ico.mp hu
      rw [cosine_first (k-u) (by omega), ite_eq_right (by omega), mul_zero]
  rw [h0, zero_div, he] at h
  simp_rw [mul_comm (cos _)]
  linarith

end FourierLowerBound.V2
