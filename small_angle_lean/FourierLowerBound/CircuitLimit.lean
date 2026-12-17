module

public import FourierLowerBound.CircuitTrace

public import Mathlib.Basic.Real.Sign
@[expose] public section

/-!
# From scalar Fejér convergence and spectral trace data to the signed score
-/
namespace FourierLowerBound.Circuit
noncomputable section
open V2 Real Filter Topology
variable (k : ℕ) (gs : List (GivensGate (PhysicalIndex k)))
    (htouch : ∀ i, i ∈ touchedCoordinates gs)
    (D : ℝ → ℝ) (a θ : ℝ → PhysicalIndex k → ℝ)
    (ha : ∀ t i, |a t i| ≤ 1)
    (hθ : ∀ t i, θ t i ∈ Set.Icc (-π) π)
    (hD : ∀ t, D t = (∑ i, a t i * Real.sign (sin (θ t i))) /
      (Fintype.card (PhysicalIndex k) : ℝ))
    (htr : ∀ (t : ℝ) (p : ℕ), (Matrix.trace (phasedWord t gs ^ p * generator k)).re =
      -(∑ i, a t i * sin (p * θ t i)))

include htouch htr in
theorem sigma_average (N : ℕ) (t : ℝ) :
    sigma k gs N t = (∑ i, a t i * (2 * ∑ p ∈ Finset.range (N+1),
      fejerWeight p N * Walk.oddWeight p * sin (p * θ t i))) /
        (Fintype.card (PhysicalIndex k) : ℝ) := by
  rw [sigma_trace k gs htouch]
  simp_rw [htr t, mul_neg, Finset.sum_neg_distrib]
  rw [neg_mul_neg, div_mul_eq_mul_div]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

include htouch ha hθ hD htr in
theorem fejer_limit_of_sign
    (hs : ∀ (N : ℕ) (x : ℝ), |2 * ∑ p ∈ Finset.range (N+1),
      fejerWeight p N * Walk.oddWeight p * sin (p * x)| ≤ (1 : ℝ))
    (hl : ∀ x ∈ Set.Icc (-π) π, Tendsto (fun N => (2:ℝ) *
      ∑ p ∈ Finset.range (N+1), fejerWeight p N * Walk.oddWeight p * sin (p * x))
      atTop (𝓝 (Real.sign (sin x)))) :
    FejerLimit k gs D := by
  constructor
  · intro N t
    rw [sigma_average k gs htouch a θ htr, abs_div, Nat.abs_cast]
    have hn : 0 < (Fintype.card (PhysicalIndex k) : ℝ) := by simp [PhysicalIndex, WalshIndex]
    apply (div_le_one hn).mpr
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_card_nsmul _ _ 1 _)
    · simp
    · intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha t i)).trans (hs N (θ t i))
  · intro t
    simp_rw [sigma_average k gs htouch a θ htr, hD t]
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    exact (hl (θ t i) (hθ t i)).const_mul (a t i)

end
end FourierLowerBound.Circuit
