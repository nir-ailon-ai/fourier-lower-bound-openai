module

public import FourierLowerBound.Pairing
public import FourierLowerBound.KernelExpansion
public import FourierLowerBound.KernelNorm
public import FourierLowerBound.Moments

@[expose] public section

/-! The implication from the score estimates to the exact 1/12 constant.
There is no assumption about the value of an integral against the kernel. -/
namespace FourierLowerBound.V2
open Real MeasureTheory

/-- The four properties isolated in §§5–7 for the difficult range. Only
the positive cosine moments which occur in the kernel are used. -/
structure ScoreBounds (k : ℕ) (b α : ℝ) (D : ℝ → ℝ) : Prop where
  integrable : Integrable D arc
  bounded : ∀ᵐ t ∂arc, |D t| ≤ 1
  mean : ∫ t, D t ∂arc = 0
  locality : ∀ u ∈ Finset.Ico 2 k, |cosineMoment D (k-u)| ≤ (1 / √2) ^ (u+1)
  core : ∀ t, |t| ≤ sin α/(2*b) → 1 - 2*b*|t|/sin α ≤ D t
  outer : ∀ᵐ t ∂arc, -(2*(b-1)/(π-α) * |t| + 2*b/(π-α)^2 * t^2) ≤ D t

theorem bound_of_score {k : ℕ} {b α : ℝ} {D : ℝ → ℝ}
    (hd : Difficult k b α) (ha : 0 < α) (ha' : α ≤ π/4) (hr : 1 ≤ b)
    (h : ScoreBounds k b α D) :
    ((k:ℝ)+1) * √(sin α)/6 ≤ b := by
  have hk : 34 ≤ k := by exact_mod_cast hd.1
  have hk0 : 0 < k := by omega
  have hw : Expansion k (W k) := fun t => W_expansion_of_squares k hk t (sine_squares k hk)
  have h₀ := expansion_mass hw
  have h₁ := (expansion_first hk hw).trans (kernelCoeff_first k hk)
  obtain ⟨hm₁,hm₂⟩ := kernel_moments (by exact_mod_cast hk0 : 0 < (k:ℝ))
    (W_continuous k) (W_nonneg k) h₀ h₁
  have hi : Integrable (fun t => W k t * D t) arc := by
    have hwi : Integrable (W k) arc := (W_continuous k).integrableOn_Icc
    exact hwi.mul_bdd (c := 1) h.integrable.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using h.bounded)
  have hb : WindowBounds k b α (W k) D :=
    ⟨W_continuous k, W_nonneg k, hi, W_height k hk, hm₁, hm₂, h.core, h.outer⟩
  apply comparison hd ha ha' hr _ (average_lower hd ha ha' hr hb)
  rw [pair_expansion hw h.integrable, h.mean, zero_div, zero_add]
  exact (le_abs_self _).trans (kernel_upper k hk0 (fun u => cosineMoment D (k-u)) h.locality).le

end FourierLowerBound.V2
