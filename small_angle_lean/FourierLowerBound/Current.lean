module

public import FourierLowerBound.CircuitSpectral
public import FourierLowerBound.PerturbSign
public import FourierLowerBound.Score
public import FourierLowerBound.Crossings
public import FourierLowerBound.CayleyTrace
public import FourierLowerBound.UnitSpectrum

@[expose] public section

/-! Integration for the December 15 manuscript.
The only use of the outer estimate is the final field of ScoreBounds.
All other fields here are derived from the exact physical circuit.
-/
namespace FourierLowerBound.V2
open Real MeasureTheory Matrix

/-- A pointwise unitary diagonalization. No continuous choice is required. -/
structure SpectralFrame (k : ℕ) (gs : List (GivensGate (PhysicalIndex k))) where
  U : ℝ → PMat k
  θ : ℝ → PhysicalIndex k → ℝ
  hu : ∀ t, U t ∈ unitaryGroup _ ℂ
  he : ∀ t, (U t)ᴴ * phasedWord t gs * U t =
    diagonal (fun i => Complex.exp ((θ t i : ℂ) * Complex.I))
  hθ : ∀ t i, θ t i ∈ Set.Icc (-π) π

theorem frame_exists (k : ℕ) (gs : List (GivensGate (PhysicalIndex k))) :
    Nonempty (SpectralFrame k gs) := by
  choose U θ hu he hθ using fun t => unitary_spectrum (phasedWord t gs) (phasedWord_unitary t gs)
  exact ⟨U, θ, hu, he, hθ⟩

noncomputable def SpectralFrame.score {k : ℕ} {gs : List (GivensGate (PhysicalIndex k))}
    (F : SpectralFrame k gs) : ℝ → ℝ := Circuit.D k F.U F.θ

/-- Outer estimate of §7, isolated to allow different proofs of this step. -/
def OuterEstimate (b α : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂arc, -(2*(b-1)/(π-α)*|t| + 2*b/(π-α)^2*t^2) ≤ D t

/-- The same crossing count must pay for every direction removed by
the compression argument. It may depend on the observation time t. -/
def PoleData (k : ℕ) (b α : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂arc, ∃ ℓ : ℝ, Nonempty (PhaseChain (2 * 2^k) b α |t| ℓ) ∧
    CayleyTrace (2 * 2^k) |t| ℓ (D t)

theorem outer_of_pole_data {k : ℕ} {b α : ℝ} {D : ℝ → ℝ}
    (ha : 0 < α) (ha' : α ≤ π/4) (hp : PoleData k b α D) :
    OuterEstimate b α D := by
  filter_upwards [hp] with t ht
  obtain ⟨ℓ, ⟨chain⟩, hcay⟩ := ht
  have hn : 0 < 2 * 2^k := by positivity
  have htr := score_from_cayley hn (abs_nonneg _) hcay
  have hh := score_from_crossings hn ha ha' (abs_nonneg _) chain htr
  rwa [sq_abs] at hh

theorem score_bounds_of_outer (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gs : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gs)
    (F : SpectralFrame k gs) (hout : OuterEstimate (visits k gs.length) α F.score) :
    ScoreBounds k (visits k gs.length) α F.score := by
  have hm : 0 < gs.length := by
    have h := physical_linear_lower_bound k α ha ha' gs hc
    have hp : 0 < 2^k := by positivity
    omega
  have lim : FejerLimit k gs F.score := Circuit.spectral_limit k gs
    (Circuit.target_touched k α ha ha' gs hc) F.U F.θ F.hu F.he F.hθ
  have core := core_of_eigenbasis k α gs F.score (Circuit.a k F.U) F.θ F.U
    F.hu F.he (by intros; rfl) (by intros; rfl)
  refine ⟨lim.integrable, Filter.Eventually.of_forall lim.bound, lim.mean hm, ?_, ?_, hout⟩
  · intro u hu
    rw [lim.coefficient hm]
    exact Circuit.mode_bound k α ha ha' gs hc u (Finset.mem_Ico.mp hu).2.le
  · intro t _
    exact core_estimate ha ha' hc core t

/-- Provides the explicit physical statement using any construction of
the required spectral data, only in the remaining parameter range. -/
theorem one_twelfth_of_outer (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (bridge : ∀ gs : List (GivensGate (PhysicalIndex k)), ComputesTarget k α gs →
      Difficult k (visits k gs.length) α →
      ∃ F : SpectralFrame k gs, OuterEstimate (visits k gs.length) α F.score) :
    LowerBound k α := by
  intro gs hc
  by_contra! hf
  have hd := necessary_range k α ha ha' gs hc hf
  obtain ⟨F, hout⟩ := bridge gs hc hd
  have h := score_bounds_of_outer k α ha ha' gs hc F hout
  have hr := (baseline k α ha ha' gs hc).1
  exact (not_le_of_gt hf) ((visits_iff k gs.length α).mpr (bound_of_score hd ha ha' hr h))

end FourierLowerBound.V2
