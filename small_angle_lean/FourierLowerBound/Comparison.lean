module

public import FourierLowerBound.Scalar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Scalar comparison of §8.3 of the 15 December manuscript.
Here k is the bit count of one half and L = k+1 is log₂ of the full width.
No spectral facts enter the reduction to the difficult range. -/
namespace FourierLowerBound.V2
open Real

def Difficult (k b α : ℝ) : Prop :=
  34 ≤ k ∧ α < 3/100 ∧ b/k < 3/100 ∧ k * sin α ≤ b

theorem difficult_of_failure {k b α : ℝ} (hk : 0 ≤ k) (hkint : k ≤ 33 ∨ 34 ≤ k)
    (ha : 0 < α) (ha' : α ≤ π / 4)
    (hrank : 1 ≤ b) (hent : k * sin α ≤ b)
    (hfail : b < (k+1) * √(sin α) / 6) : Difficult k b α := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have ht := sqrt_pos_of_pos hs
  have ht2 := sq_sqrt hs.le
  have ht1 : √(sin α) ≤ 1 := by nlinarith [sin_le_one α]
  have hk1 : 1 ≤ k := by nlinarith [mul_le_mul_of_nonneg_left ht1 hk]
  have hsmall : 36 * b ^ 2 < (k+1)^2 * sin α := by
    have e := (sq_lt_sq₀ (show 0 ≤ 6*b by linarith)
      (show 0 ≤ (k+1) * √(sin α) by positivity)).mpr (by linarith)
    rw [mul_pow, mul_pow, ht2] at e
    linarith
  have hk34 : 34 ≤ k := by
    by_contra! h
    have hk33 := hkint.resolve_right (not_le.mpr h)
    have hs' : (k+1)^2 ≤ 36*k := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hk33)]
    have hb2 : b ≤ b^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hs' hs.le, hb2, hent, hsmall]
  have htlim : √(sin α) < 35/204 := by
    have h₁ : 6*k*√(sin α) < k+1 := by
      apply lt_of_mul_lt_mul_right _ ht.le
      rw [mul_assoc, ← sq, ht2]
      linarith
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left h hk, hk34, h₁]
  have han : α < 3/100 := by
    by_contra! h
    have hsin := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π / 2) ≤ 3 / 100 by linarith [pi_pos]) (show α ≤ π/2 by linarith [pi_pos]) h
    have hmin := sin_ge_sub_cube (show (0:ℝ) ≤ 3/100 by norm_num)
    have hsq := (sq_lt_sq₀ ht.le (by norm_num : (0:ℝ) ≤ 35/204)).mpr htlim
    linarith only [hmin, hsin, ht2, hsq]
  refine ⟨hk34, han, ?_, hent⟩
  apply (div_lt_iff₀ (by linarith : 0 < k)).mpr
  nlinarith only [hfail, hk34, mul_lt_mul_of_pos_left htlim (show 0 < k+1 by positivity)]

private theorem constants {α : ℝ} (ha : α < 3/100) :
    2*π/(π-α) ≤ 202/100 ∧ π^2/(π-α) + π^4/(2*(π-α)^2) ≤ 9 := by
  have hlo : 311/100 < π-α := by linarith [pi_gt_d2]
  have hpi : π ≤ 22/7 := by linarith [pi_lt_d4]
  have hp : 0 < π-α := by linarith
  constructor
  · apply (div_le_iff₀ hp).mpr
    linarith [pi_gt_d2]
  · calc
      _ ≤ (22/7:ℝ)^2/(311/100) + (22/7:ℝ)^4/(2*(311/100)^2) := by
        have hπ := pi_pos
        gcongr
      _ ≤ 9 := by norm_num

/-- The right side of (38) is strictly smaller than 2.02b. -/
theorem absorb {k b α : ℝ} (hd : Difficult k b α) (hr : 1 ≤ b) :
    2*π/(π-α) * (b-1) + (π^2/(π-α) + π^4/(2*(π-α)^2)) * (b/k)
      + 2000/k^2 < 202/100 * b := by
  obtain ⟨hk,ha,hfrac,_⟩ := hd
  obtain ⟨h₁,h₂⟩ := constants ha
  have hk' : 0 < k := by linarith
  have hb' : 0 < b := by linarith
  have herr : 2000/k^2 ≤ (2000:ℝ)/34^2 := by gcongr
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ b/k), hfrac, herr]

/-- Compare the upper and lower estimates for one and the same average.
The hypotheses are the estimates of §8 before constants are rounded. -/
theorem comparison {k b α avg : ℝ} (hd : Difficult k b α)
    (ha : 0 < α) (ha' : α ≤ π/4) (hr : 1 ≤ b)
    (hu : avg ≤ 2000 / k^3)
    (hl : 3*k*sin α/(16*π*b)
      - 2*(b-1)/(π-α) * (π/k + π^2/(2*k^2))
      - 2*b/(π-α)^2 * (π^4/(4*k^2)) ≤ avg) :
    (k+1) * √(sin α) / 6 ≤ b := by
  have hk := hd.1
  have hk' : 0 < k := by linarith
  have hb' : 0 < b := by linarith
  have hρ : 0 < π-α := by linarith [pi_pos]
  have hπ := pi_pos
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hcalc : 3*k^2*sin α/(16*π*b) < 202/100 * b := by
    apply lt_of_le_of_lt _ (absorb hd hr)
    have hmain := mul_le_mul_of_nonneg_left (hl.trans hu) hk'.le
    have haux : 0 ≤ π^2/((π-α)*k) := by positivity
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hmain + haux
  by_contra! hfail
  have hroot := (sq_lt_sq₀ (show 0 ≤ 6*b by positivity)
    (show 0 ≤ (k+1)*√(sin α) by positivity)).mpr (show 6*b < (k+1)*√(sin α) by linarith)
  rw [mul_pow, mul_pow, sq_sqrt hs.le] at hroot
  have hratio : 34^2 * (k+1)^2 ≤ 35^2 * k^2 := by
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hπ' : π < 22/7 := by linarith [pi_lt_d4]
  have hfinal := (div_lt_iff₀ (by positivity : 0 < 16*π*b)).mp hcalc
  linarith only [hroot, hfinal, mul_le_mul_of_nonneg_right hratio hs.le,
    mul_lt_mul_of_pos_right hπ' (show 0 < b^2 by positivity), sq_nonneg b]

end FourierLowerBound.V2
