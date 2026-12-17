module

public import FourierLowerBound.TouchCount
public import FourierLowerBound.Conditional

@[expose] public section

/-!
The original reduction to PhysicalSpectralBridge is kept for comparison.
The unconditional 1/12 theorem is V2.physical_one_twelfth in Main.lean.
It uses a different spectral estimate and needs no certificate hypothesis.
-/
namespace FourierLowerBound

def PhysicalSpectralBridge : Prop :=
  ∀ (k : ℕ) (α : ℝ), 64 ≤ k → 0 < α → α ≤ Real.pi / 4 →
    ∀ gates : List (GivensGate (PhysicalIndex k)), ComputesTarget k α gates →
      SpectralCertificate (k : ℝ) (Real.sin α)
        (2 * (gates.length : ℝ) / (2 * (2 : ℝ) ^ k))

/-- The requested physical theorem with its outstanding analytic obligation
visible as the first argument. It is not an unconditional formal certification. -/
theorem physical_sqrt_lower_bound_of_bridge (bridge : PhysicalSpectralBridge)
    (k : ℕ) (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ Real.pi / 4)
    (gates : List (GivensGate (PhysicalIndex k)))
    (hcompute : ComputesTarget k α gates) :
    (1 / 524288 : ℝ) * (2 * (2 : ℝ) ^ k) *
      max 1 (Real.sqrt (Real.sin α) * (k : ℝ)) ≤ (gates.length : ℝ) := by
  have hn : (0 : ℝ) < 2 * (2 : ℝ) ^ k := by positivity
  have hbase := physical_linear_lower_bound k α hα hα₁ gates hcompute
  have hbaseR : (2 : ℝ) * 2 ^ k ≤ 2 * (gates.length : ℝ) := by
    exact_mod_cast hbase
  have hm : (0 : ℝ) < gates.length := by linarith
  have hs : 0 ≤ Real.sin α := le_of_lt
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos]))
  apply conditional_explicit_lower_bound (2 * (2 : ℝ) ^ k)
    (gates.length : ℝ) (k : ℝ) (Real.sin α) hn hm (by positivity)
    hs (Real.sin_le_one α) (by linarith)
  intro hk
  exact bridge k α (by exact_mod_cast hk) hα hα₁ gates hcompute

end FourierLowerBound
