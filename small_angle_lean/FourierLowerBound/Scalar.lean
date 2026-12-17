module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Scalar estimates for the original semicircle argument.
The unconditional 1/12 theorem is V2.physical_one_twelfth in Main.lean.
It uses a different spectral estimate and needs no certificate hypothesis.
-/
namespace FourierLowerBound

/-- Extract the square-root bound from the two branches of the spectral estimate.
The weaker coefficient `ε` works in both branches when `0 < ε ≤ 1`. -/
theorem sqrt_bound_of_min_estimate
    (a b s ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : ε * min 1 (a * s / b) ≤ b / a) :
    ε * a * Real.sqrt s ≤ b := by
  have hroot : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hroot_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hroot_one : Real.sqrt s ≤ 1 := by nlinarith
  by_cases hbranch : 1 ≤ a * s / b
  · rw [min_eq_left hbranch, mul_one] at h
    have hbase : ε * a ≤ b := (le_div_iff₀ ha).mp h
    have hmul := mul_le_mul_of_nonneg_left hroot_one (le_of_lt (mul_pos hε ha))
    nlinarith
  · rw [min_eq_right (le_of_not_ge hbranch)] at h
    have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp h) (le_of_lt hb)
    have hquad : ε * a ^ 2 * s ≤ b ^ 2 := by
      calc
        ε * a ^ 2 * s = (ε * (a * s / b) * a) * b := by
          field_simp [ne_of_gt hb]
        _ ≤ b * b := hmul
        _ = b ^ 2 := by ring
    have hscale : ε ^ 2 ≤ ε := by nlinarith
    have hscaled := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ a ^ 2 * s by positivity)
    have hsq : (ε * a * Real.sqrt s) ^ 2 ≤ b ^ 2 := by
      calc
        (ε * a * Real.sqrt s) ^ 2 = ε ^ 2 * (a ^ 2 * s) := by
          rw [mul_pow, mul_pow, hroot_sq]
          ring
        _ ≤ ε * (a ^ 2 * s) := hscaled
        _ ≤ b ^ 2 := by nlinarith [hquad]
    exact (sq_le_sq₀ (by positivity) (le_of_lt hb)).mp hsq

/-- Rescale the dimensionless conclusion `b ≥ ε a √s` to a gate count. -/
theorem gate_bound_of_min_estimate
    (n m k a s ε : ℝ) (hn : 0 < n) (hm : 0 < m)
    (_hk : 0 ≤ k) (ha : 0 < a) (hka : k / 32 ≤ a)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : ε * min 1 (a * s / (2 * m / n)) ≤ (2 * m / n) / a) :
    (ε / 64) * n * k * Real.sqrt s ≤ m := by
  have hb : 0 < 2 * m / n := by positivity
  have hscalar := sqrt_bound_of_min_estimate a (2 * m / n) s ε
    ha hb hs hs₁ hε hε₁ h
  have hscaled := mul_le_mul_of_nonneg_left hka
    (show 0 ≤ ε * Real.sqrt s by positivity)
  have haux : ε * (k / 32) * Real.sqrt s ≤ 2 * m / n := by
    nlinarith [hscalar, hscaled]
  have hprod := (le_div_iff₀ hn).mp haux
  nlinarith [hprod]

/-- Combine a linear bound and an angle-dependent bound without losing a constant. -/
theorem combine_rank_and_angle
    (m n k s C : ℝ)
    (hrank : C * n ≤ m)
    (hangle : C * n * (Real.sqrt s * k) ≤ m) :
    C * n * max 1 (Real.sqrt s * k) ≤ m := by
  rcases le_total 1 (Real.sqrt s * k) with h | h
  · simpa [max_eq_right h] using hangle
  · simpa [max_eq_left h] using hrank

end FourierLowerBound
