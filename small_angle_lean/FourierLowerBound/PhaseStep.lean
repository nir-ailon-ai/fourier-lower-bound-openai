module

public import FourierLowerBound.CayleyTrace

@[expose] public section

/-! The min–max step of Section 7.3. Ties in the ordered eigenvalues
do not matter. The two endpoint subspaces can be chosen independently. -/
namespace FourierLowerBound.V2
open Module Real

private theorem common_unit_vector {n : ℕ} (U V : Submodule ℂ (CutSpace n))
    (h : n < finrank ℂ U + finrank ℂ V) :
    ∃ x : CutSpace n, x ∈ U ∧ x ∈ V ∧ ‖x‖ = 1 := by
  have hi : U ⊓ V ≠ ⊥ := by
    intro hbot
    have hdim := U.finrank_sup_add_finrank_inf_eq V
    have hsup : finrank ℂ (U ⊔ V : Submodule ℂ (CutSpace n)) ≤ n := by
      simpa only [CutSpace, finrank_euclideanSpace, Fintype.card_fin] using
        (U ⊔ V : Submodule ℂ (CutSpace n)).finrank_le
    rw [hbot] at hdim
    simp at hdim
    omega
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  refine ⟨(↑‖y‖ : ℂ)⁻¹ • y, U.smul_mem _ hy.1, V.smul_mem _ hy.2, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Positive weights on a regular interval and spectral subspaces for
the j-th principal argument at each end. U spans indices j through n
at the left, V spans 1 through j at the right. Their dimensions sum
to at least n+1. The hypotheses are separate endpoint Rayleigh bounds. -/
def RegularStep (n : ℕ) (u v θ φ : ℝ) : Prop :=
  ∃ (q : ℕ) (a : CutSpace n → Fin q → ℝ) (ψ : Fin q → ℝ)
    (U V : Submodule ℂ (CutSpace n)),
    n < finrank ℂ U + finrank ℂ V ∧
    (∀ x : CutSpace n, ‖x‖ = 1 →
      (∀ i, 0 ≤ a x i) ∧ (∑ i, a x i) = 1 ∧
      (∀ t ∈ Set.Icc u v, ∀ i, a x i ≠ 0 → sin ((t+ψ i)/2) ≠ 0)) ∧
    (∀ x ∈ U, ‖x‖ = 1 → θ ≤ 2 * arctan (cayleyMean (a x) ψ u)) ∧
    (∀ x ∈ V, ‖x‖ = 1 → 2 * arctan (cayleyMean (a x) ψ v) ≤ φ)

theorem advance_regular {n : ℕ} {u v θ φ : ℝ} (huv : u ≤ v)
    (h : RegularStep n u v θ φ) : v-u ≤ φ-θ := by
  obtain ⟨q, a, ψ, U, V, hd, ha, hU, hV⟩ := h
  obtain ⟨x, hx, hy, hn⟩ := common_unit_vector U V hd
  obtain ⟨hw, h1, hp⟩ := ha x hn
  linarith only [hU x hx hn, hV x hy hn, cayley_advance (a x) ψ hw h1 huv hp]

/-- A closed segment in the trajectory accounting can have a pole at
one or both ends. Its elapsed time and angular displacement are limits
from within the segment. Only regular subintervals need Rayleigh data.
Allow an empty segment at the terminal time. -/
def PhaseStep (n : ℕ) (duration advance : ℝ) : Prop :=
  (duration = 0 ∧ advance = 0) ∨
  ∀ ε : ℝ, 0 < ε → ∃ u v θ φ : ℝ, u ≤ v ∧
    |duration - (v - u)| ≤ ε ∧ |advance - (φ - θ)| ≤ ε ∧ RegularStep n u v θ φ

theorem speed_of_phaseStep {n : ℕ} {d v : ℝ} (h : PhaseStep n d v) : d ≤ v := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact le_rfl
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, w, θ, φ, hu, hd, hv, hs⟩ := h (ε/2) (by positivity)
  linarith only [(abs_le.mp hd).2, (abs_le.mp hv).1, advance_regular hu hs]

end FourierLowerBound.V2
