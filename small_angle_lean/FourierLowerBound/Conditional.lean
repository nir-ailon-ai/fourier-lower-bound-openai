module

public import FourierLowerBound.Scalar

@[expose] public section

/-!
The original scalar certificate gave a conditional bound with constant 2⁻¹⁹.
The unconditional 1/12 theorem is V2.physical_one_twelfth in Main.lean.
It uses a different spectral estimate and needs no certificate hypothesis.
-/
namespace FourierLowerBound

/-- The precise scalar certificate still to be derived from the physical word. -/
def SpectralCertificate (k s b : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ k / 32 ≤ a ∧
    (1 / 8192 : ℝ) * min 1 (a * s / b) ≤ b / a

/-- The explicit `2⁻¹⁹` bound, conditional on rank and the spectral certificate.
The small-`k` branch uses only rank, uniformly even when `s` tends to zero. -/
theorem conditional_explicit_lower_bound
    (n m k s : ℝ) (hn : 0 < n) (hm : 0 < m) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hrank : n / 2 ≤ m)
    (hspectral : 64 ≤ k → SpectralCertificate k s (2 * m / n)) :
    (1 / 524288 : ℝ) * n * max 1 (Real.sqrt s * k) ≤ m := by
  have hlinear : (1 / 524288 : ℝ) * n ≤ m := by nlinarith
  apply combine_rank_and_angle m n k s (1 / 524288) hlinear
  by_cases hlarge : 64 ≤ k
  · obtain ⟨a, ha, hka, hspec⟩ := hspectral hlarge
    have hresult := gate_bound_of_min_estimate n m k a s (1 / 8192)
      hn hm hk ha hka hs hs₁ (by norm_num) (by norm_num) hspec
    norm_num at hresult ⊢
    nlinarith [hresult]
  · have hk₁ : k ≤ 64 := le_of_lt (lt_of_not_ge hlarge)
    have hroot : Real.sqrt s ≤ 1 := by
      nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
    have hprod := mul_le_mul_of_nonneg_right hroot hk
    have hrootk : Real.sqrt s * k ≤ 64 := by nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hrootk (le_of_lt hn)
    nlinarith [hscaled]

end FourierLowerBound
