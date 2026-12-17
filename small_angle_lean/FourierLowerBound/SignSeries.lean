module

public import FourierLowerBound.Fejer
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-! Scalar Fejér convergence in §5.1, including the two jumps. We integrate
the kernel over the opposite semicircle and bound its mass there directly. -/
namespace FourierLowerBound.V2
open Real MeasureTheory Set Filter Topology

noncomputable def signPoly (N : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ p ∈ Finset.range (N+1),
    fejerWeight p N * Walk.oddWeight p * sin (p*x)

private noncomputable def fk (N : ℕ) (x : ℝ) : ℝ :=
  2 * (∑ p ∈ Finset.range (N+1), fejerWeight p N * cos (p*x)) - 1

private theorem fk_id (N : ℕ) (x : ℝ) :
    ((N:ℝ)+1) * (1-cos x) * fk N x = 1-cos (((N:ℝ)+1)*x) := by
  let L := (N:ℝ)+1
  let F := fun p : ℕ => (L-p) * (cos (((p:ℝ)-1)*x) - cos (p*x)) - cos (p*x)
  have hL : 0 < L := by unfold L; positivity
  have hstep (p : ℕ) (h : p ∈ Finset.range (N+1)) :
      2 * L * (1-cos x) * (fejerWeight p N * cos (p*x)) = F (p+1) - F p := by
    have hp : (p:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp h))
    have hw : L * fejerWeight p N = L-p := by
      change L * max 0 (1 - (p:ℝ)/L) = _
      rw [max_eq_right (by rw [sub_nonneg, div_le_iff₀ hL]; unfold L; linarith)]
      field_simp
    have htrig := two_mul_cos_mul_cos ((p:ℝ)*x) x
    simp only [F, Nat.cast_succ, add_sub_cancel_right, sub_mul, add_mul, one_mul]
    linear_combination (2 * (1-cos x) * cos (p*x)) * hw - (L-p) * htrig
  have hs := Finset.sum_congr rfl hstep
  rw [← Finset.mul_sum, Finset.sum_range_sub] at hs
  simp only [F, L, Nat.cast_succ, Nat.cast_zero, zero_mul, sub_zero, zero_sub, neg_mul,
    one_mul, cos_neg, cos_zero, sub_self] at hs
  unfold fk
  linarith only [hs]

private theorem fk_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fk N x := by
  rcases (cos_le_one x).lt_or_eq with h | h
  · apply nonneg_of_mul_nonneg_right _ (mul_pos (by positivity : 0 < (N:ℝ)+1) (sub_pos.mpr h))
    rw [fk_id]
    exact sub_nonneg.mpr (cos_le_one _)
  have hs : sin x = 0 := by nlinarith [sin_sq_add_cos_sq x]
  have hc (p : ℕ) : cos (p*x) = 1 := by
    induction p with
    | zero => simp
    | succ p ih => rw [Nat.cast_succ, add_mul, one_mul, cos_add, ih, h, hs]; ring
  have ha : 1 ≤ ∑ p ∈ Finset.range (N+1), fejerWeight p N * cos (p*x) := by
    simp_rw [hc, mul_one]
    apply le_trans _ (Finset.single_le_sum (f := fun p => fejerWeight p N)
      (fun i _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    simp [fejerWeight]
  unfold fk
  linarith

private theorem wave_integral (p : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..π, cos ((p:ℝ) * (x+t))) =
      (if p = 0 then π else 0) - π * Walk.oddWeight p * sin (p*x) := by
  by_cases hp : p = 0
  · subst p; simp [Walk.oddWeight]
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  rw [intervalIntegral.integral_comp_add_left (fun t => cos ((p:ℝ)*t)),
    intervalIntegral.integral_comp_mul_left cos hp', integral_cos, add_zero,
    mul_add, sin_add_nat_mul_pi, smul_eq_mul, ite_eq_right hp]
  rcases Nat.mod_two_eq_zero_or_one p with he|ho
  · have h : Even p := Nat.even_iff.mpr he
    simp [Walk.oddWeight, he, h.neg_one_pow]
  · have h : Odd p := Nat.odd_iff.mpr ho
    rw [h.neg_one_pow, Walk.oddWeight, ite_eq_left ho]
    have := pi_pos
    field_simp
    ring

private theorem opposite (N : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..π, fk N (x+t)) = π * (1 - signPoly N x) := by
  let f (p : ℕ) (t : ℝ) := fejerWeight p N * cos (p*(x+t))
  have hi (p : ℕ) (_ : p ∈ Finset.range (N+1)) :
      IntervalIntegrable (f p) volume 0 π := (show Continuous (f p) by unfold f; fun_prop).intervalIntegrable _ _
  unfold fk
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum hi]
  unfold f
  simp_rw [intervalIntegral.integral_const_mul, wave_integral, mul_sub, mul_ite, mul_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hz : fejerWeight 0 N = 1 := by simp [fejerWeight]
  simp only [hz, Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte, one_mul, sub_zero,
    smul_eq_mul, mul_one]
  unfold signPoly
  simp_rw [show ∀ p : ℕ, fejerWeight p N * (π * Walk.oddWeight p * sin (p*x)) =
    π * (fejerWeight p N * Walk.oddWeight p * sin (p*x)) from fun p => by ring]
  rw [← Finset.mul_sum]
  ring

theorem signPoly_odd (N : ℕ) (x : ℝ) : signPoly N (-x) = -signPoly N x := by
  simp [signPoly, mul_neg, sin_neg, Finset.sum_neg_distrib]

private theorem signPoly_le (N : ℕ) (x : ℝ) : signPoly N x ≤ 1 := by
  have h : 0 ≤ ∫ t in (0:ℝ)..π, fk N (x+t) :=
    intervalIntegral.integral_nonneg pi_pos.le (fun t _ => fk_nonneg N _)
  rw [opposite] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pi_pos)

theorem signPoly_bound (N : ℕ) (x : ℝ) : |signPoly N x| ≤ 1 := by
  have h := signPoly_le N (-x)
  rw [signPoly_odd] at h
  exact abs_le.mpr ⟨by linarith, signPoly_le N x⟩

private theorem signPoly_limit_pos {x : ℝ} (hx : 0 < x) (hx' : x < π) :
    Tendsto (fun N => signPoly N x) atTop (𝓝 1) := by
  obtain ⟨v, hv, hvmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_isMinOn
    (nonempty_Icc.mpr pi_pos.le)
    (show ContinuousOn (fun t : ℝ => 1-cos (x+t)) (Icc 0 π) by fun_prop)
  let δ := 1-cos (x+v)
  have hd : 0 < δ := by
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < (x+v)/2 by linarith [hv.1])
      (by linarith [hv.2])
    have h := sin_sq_eq_half_sub ((x+v)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    unfold δ
    nlinarith
  have hlo (N : ℕ) : 1 - (2/δ)/((N:ℝ)+1) ≤ signPoly N x := by
    have hi : IntervalIntegrable (fun t => fk N (x+t)) volume 0 π := by
      apply Continuous.intervalIntegrable; unfold fk; fun_prop
    have h := intervalIntegral.integral_mono_on pi_pos.le hi
      (g := fun _ => (2/δ)/((N:ℝ)+1)) (continuous_const.intervalIntegrable _ _)
      (by
        intro t ht
        rw [le_div_iff₀ (by positivity), le_div_iff₀ hd]
        have hmin : δ ≤ 1-cos (x+t) := hvmin ht
        have hmul := mul_le_mul_of_nonneg_left hmin
          (mul_nonneg (fk_nonneg N (x+t)) (by positivity : 0 ≤ (N:ℝ)+1))
        linarith only [hmul, fk_id N (x+t), neg_one_le_cos (((N:ℝ)+1)*(x+t))])
    rw [opposite, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith only [le_of_mul_le_mul_left h pi_pos]
  have hm : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := 2/δ)).div_atTop hm)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlo
    (fun N => signPoly_le N x)

theorem signPoly_limit {x : ℝ} (h : x ∈ Set.Icc (-π) π) :
    Tendsto (fun N => signPoly N x) atTop (𝓝 (Real.sign (sin x))) := by
  rcases h with ⟨hl,hu⟩
  rcases hl.eq_or_lt with he|hl
  · subst x; simp [signPoly, mul_neg, sin_nat_mul_pi]
  rcases hu.eq_or_lt with he|hu
  · subst x; simp [signPoly, sin_nat_mul_pi]
  rcases lt_trichotomy x 0 with hn|hz|hp
  · have hm := (signPoly_limit_pos (neg_pos.mpr hn) (by linarith : -x < π)).neg
    simp_rw [signPoly_odd, neg_neg] at hm
    rw [Real.sign_of_neg (sin_neg_of_neg_of_neg_pi_lt hn hl)]
    exact hm
  · subst x; simp [signPoly]
  · rw [Real.sign_of_pos (sin_pos_of_pos_of_lt_pi hp hu)]
    exact signPoly_limit_pos hp hu

end FourierLowerBound.V2
