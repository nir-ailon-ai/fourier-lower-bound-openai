module

public import FourierLowerBound.CayleyTrace
public import FourierLowerBound.PerturbCore
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace FourierLowerBound.V2.Fixed
open Matrix Module
open scoped InnerProductSpace
noncomputable section

/-- If T is strictly negative on the image of ker R under N and
N does not collapse any nonzero kernel vector, the codimension lost
is at most the output dimension of R. We derive injectivity from the
same strict inequality, without assuming N is invertible everywhere. -/
theorem trace_image_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T N : E →ₗ[ℂ] E) (R : E →ₗ[ℂ] F)
    (hc : ∀ x : E, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ 1)
    (hd : ∀ x : E, R x = 0 → x ≠ 0 → (⟪N x, T (N x)⟫_ℂ).re < 0) :
    (LinearMap.trace ℂ E T).re ≤ (finrank ℂ F : ℝ) := by
  let L := N.comp (LinearMap.ker R).subtype
  let J := LinearMap.range L
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    have he := hd x.val (LinearMap.mem_ker.mp x.property)
      (fun hv => h (Subtype.ext hv))
    change N x.val = 0 at hx
    simp [hx] at he
  have heq : finrank ℂ J = finrank ℂ (LinearMap.ker R) :=
    LinearMap.finrank_range_of_inj hinj
  have hdim : finrank ℂ Jᗮ ≤ finrank ℂ F := by
    have h₀ := J.finrank_add_finrank_orthogonal
    have h₁ := R.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range R).finrank_le
    omega
  let P := Jᗮ.orthogonalProjectionOnto.toLinearMap
  have hr : finrank ℂ (LinearMap.range P) ≤ finrank ℂ F := (LinearMap.range P).finrank_le.trans hdim
  refine (trace_le_range T P hc ?_).trans (by exact_mod_cast hr)
  intro x hx hn
  have hj : x ∈ J := by
    change Jᗮ.orthogonalProjectionOnto x = 0 at hx
    simpa using (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx)
  obtain ⟨z,rfl⟩ := hj
  have hne : z.val ≠ 0 := by
    intro hz
    have hz' : z = 0 := Subtype.ext hz
    simp [hz'] at hn
  exact (hd z.val (LinearMap.mem_ker.mp z.property) hne).le

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem form_change (P : Matrix ι κ ℂ) (S : Matrix ι ι ℂ) (x : κ → ℂ) :
    star x ⬝ᵥ (Pᴴ * S * P) *ᵥ x = star (P *ᵥ x) ⬝ᵥ S *ᵥ (P *ᵥ x) := by
  rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem preserve (P : Matrix ι κ ℂ) (hp : Pᴴ * P = 1) (x y : κ → ℂ) :
    star (P *ᵥ x) ⬝ᵥ P *ᵥ y = star x ⬝ᵥ y := by
  rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hp, Matrix.one_mulVec]

omit [DecidableEq ι] in
theorem size_eq (x : ι → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [DecidableEq ι] in
theorem contraction (S : Matrix ι ι ℂ) (hS : ∀ x, star (S *ᵥ x) ⬝ᵥ S *ᵥ x = star x ⬝ᵥ x)
    (x : ι → ℂ) : (star x ⬝ᵥ S *ᵥ x).re ≤ (star x ⬝ᵥ x).re := by
  have ht := Matrix.star_dotProduct (S *ᵥ x) x
  have h : 0 ≤ (star (x - S *ᵥ x) ⬝ᵥ (x - S *ᵥ x)).re := by
    rw [size_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hS, ht, Complex.star_def,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.conj_re] at h
  linarith

omit [DecidableEq δ] in
theorem compression_le (P : Matrix ι κ ℂ) (hp : Pᴴ * P = 1)
    (S : Matrix ι ι ℂ) (hs : Sᴴ * S = 1)
    (N : Matrix κ κ ℂ) (R : Matrix δ κ ℂ)
    (hd : ∀ x : κ → ℂ, R *ᵥ x = 0 → x ≠ 0 →
      (star (P *ᵥ N *ᵥ x) ⬝ᵥ S *ᵥ (P *ᵥ N *ᵥ x)).re < 0) :
    (Matrix.trace (Pᴴ * S * P)).re ≤ (Fintype.card δ : ℝ) := by
  let T := Pᴴ * S * P
  have ht := trace_image_le (Matrix.toEuclideanLin T) (Matrix.toEuclideanLin N)
    (Matrix.toEuclideanLin R)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    finrank_euclideanSpace] at ht
  apply ht
  · intro x hn
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (star x.ofLp ⬝ᵥ (Pᴴ * S * P) *ᵥ x.ofLp).re ≤ 1
    rw [form_change]
    apply (contraction S (fun v => preserve S hs v v) _).trans
    rw [preserve P hp, size_eq, ← EuclideanSpace.norm_sq_eq, hn, one_pow]
  · intro x hx hn
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (star (N *ᵥ x.ofLp) ⬝ᵥ (Pᴴ * S * P) *ᵥ (N *ᵥ x.ofLp)).re < 0
    rw [form_change]
    exact hd x.ofLp (congrArg (fun y => WithLp.ofLp y) hx)
      (fun h => hn (congrArg (WithLp.toLp 2) h))

end
end FourierLowerBound.V2.Fixed
