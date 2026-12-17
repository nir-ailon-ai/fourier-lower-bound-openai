module

public import FourierLowerBound.Cayley
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
Trace comparison in Section 7.2. Take the negative eigenspace as the
ambient space of a compression. Simultaneous vanishing of all intervening
pole components is a kernel of a map into the space of pole coordinates.
An orthogonal splitting and rank-nullity control the remaining trace.
-/
namespace FourierLowerBound.V2
open Module
open scoped InnerProductSpace

private theorem trace_projected_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (K : Submodule ℂ E) {c : ℝ}
    (h : ∀ x : E, x ∈ K → ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ c) :
    (LinearMap.trace ℂ E (T.comp K.starProjection.toLinearMap)).re ≤
      (finrank ℂ K : ℝ) * c := by
  let b := stdOrthonormalBasis ℂ K
  let p := K.orthogonalProjectionOnto.toLinearMap
  let i := K.subtype
  let L := T.comp i
  change (LinearMap.trace ℂ E (L.comp p)).re ≤ _
  rw [LinearMap.trace_comp_comm' p L, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  calc
    _ ≤ ∑ _j : Fin (finrank ℂ K), c := by
      apply Finset.sum_le_sum
      intro j _
      change (⟪b j, K.orthogonalProjectionOnto (T (b j : E))⟫_ℂ).re ≤ _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact h _ (b j).property (b.norm_eq_one j)
    _ = _ := by simp [nsmul_eq_mul]

/-- A quadratic-form contraction which is nonpositive on the kernel of R
has real trace at most the rank of R. -/
theorem trace_le_range {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →ₗ[ℂ] E) (R : E →ₗ[ℂ] F)
    (hc : ∀ x : E, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ 1)
    (h : ∀ x : E, R x = 0 → ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ 0) :
    (LinearMap.trace ℂ E T).re ≤ (finrank ℂ (LinearMap.range R) : ℝ) := by
  let K := LinearMap.ker R
  have h₀ := trace_projected_le T K (c := 0) (fun x hx => h x (LinearMap.mem_ker.mp hx))
  have h₁ := trace_projected_le T Kᗮ (c := 1) (fun x _ => hc x)
  have eq : T = T.comp K.starProjection.toLinearMap +
      T.comp Kᗮ.starProjection.toLinearMap := by
    ext x
    change T x = T (K.starProjection x) + T (Kᗮ.starProjection x)
    rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal]
  have hd : finrank ℂ Kᗮ = finrank ℂ (LinearMap.range R) := by
    have hd₀ := K.finrank_add_finrank_orthogonal
    have hd₁ := R.finrank_range_add_finrank_ker
    change finrank ℂ (LinearMap.range R) + finrank ℂ K = finrank ℂ E at hd₁
    omega
  rw [eq, map_add, Complex.add_re, ← hd]
  linarith only [h₀, h₁]

abbrev CutSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Data carried by the compression to the negative spectral subspace.
Here T is the compression of S to that subspace, R lists the components
at all intervening poles, and c is the positive scalar tan(α/2).
Only weights of surviving vectors must be pole-free. -/
def CayleyTrace (n : ℕ) (t ℓ score : ℝ) : Prop :=
  ∃ (d m q : ℕ) (T : CutSpace d →ₗ[ℂ] CutSpace d)
    (R : CutSpace d →ₗ[ℂ] CutSpace m) (c : ℝ)
    (a : CutSpace d → Fin q → ℝ) (ψ : Fin q → ℝ),
    (m : ℝ) ≤ ℓ ∧ 0 < c ∧
    score = -2 * (LinearMap.trace ℂ (CutSpace d) T).re / n ∧
    (∀ x : CutSpace d, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ 1) ∧
    (∀ x : CutSpace d, R x = 0 → ‖x‖ = 1 →
      (∀ i, 0 ≤ a x i) ∧
      (∀ r ∈ Set.Icc 0 t, ∀ i, a x i ≠ 0 → Real.sin ((r+ψ i)/2) ≠ 0) ∧
      cayleyMean (a x) ψ 0 = c * (⟪x, T x⟫_ℂ).re ∧
      cayleyMean (a x) ψ t ≤ 0)

theorem score_from_cayley {n : ℕ} {t ℓ score : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (h : CayleyTrace n t ℓ score) : -2 * ℓ / n ≤ score := by
  obtain ⟨d, m, q, T, R, c, a, ψ, hm, hc, hscore, hnorm, hp⟩ := h
  have hT : (LinearMap.trace ℂ (CutSpace d) T).re ≤
      (finrank ℂ (LinearMap.range R) : ℝ) := by
    apply trace_le_range T R hnorm
    intro x hx hx'
    obtain ⟨ha, hnopole, h₀, h₁⟩ := hp x hx hx'
    have hy := (cayley_mono (a x) ψ ha ht hnopole).trans h₁
    rw [h₀] at hy
    exact nonpos_of_mul_nonpos_right hy hc
  have hrank : finrank ℂ (LinearMap.range R) ≤ m := by
    simpa only [CutSpace, finrank_euclideanSpace, Fintype.card_fin] using
      (LinearMap.range R).finrank_le
  have hℓ := hT.trans ((show (finrank ℂ (LinearMap.range R) : ℝ) ≤ m by
    exact_mod_cast hrank).trans hm)
  rw [hscore]
  exact div_le_div_of_nonneg_right (by linarith only [hℓ]) (by positivity)

end FourierLowerBound.V2
