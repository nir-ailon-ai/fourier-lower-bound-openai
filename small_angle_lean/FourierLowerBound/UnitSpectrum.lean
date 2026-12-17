module

public import FourierLowerBound.Perturb
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Unitary spectral resolution, obtained from joint eigenspaces of two Hermitian matrices. -/
@[expose] public section
namespace FourierLowerBound.V2
open Matrix Real Module.End
noncomputable section

private theorem joint_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : Module.End ℂ E} (ha : A.IsSymmetric)
    (hb : B.IsSymmetric) (hab : Commute A B) {ι : Type*} [Fintype ι]
    (hn : Module.finrank ℂ E = Fintype.card ι) :
    ∃ b : OrthonormalBasis ι ℂ E, ∀ j, ∃ a c : ℂ,
      A (b j) = a • b j ∧ B (b j) = c • b j := by
  classical
  let V := fun p : B.Eigenvalues × A.Eigenvalues =>
    eigenspace A p.2.val ⊓ eigenspace B p.1.val
  have ho : OrthogonalFamily ℂ (fun p => V p) (fun p => (V p).subtypeₗᵢ) := by
    apply (ha.orthogonalFamily_eigenspace_inf_eigenspace hb).comp
      (f := fun p : B.Eigenvalues × A.Eigenvalues => (p.1.val, p.2.val))
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hi : DirectSum.IsInternal V := by
    rw [ho.isInternal_iff, Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← ha.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hb hab]
    refine iSup_le fun a => iSup_le fun c => ?_
    by_cases h₁ : eigenspace A a = ⊥
    · simp [h₁]
    by_cases h₂ : eigenspace B c = ⊥
    · simp [h₂]
    exact le_iSup V (⟨c, hasEigenvalue_iff.mpr h₂⟩, ⟨a, hasEigenvalue_iff.mpr h₁⟩)
  refine ⟨(hi.subordinateOrthonormalBasis hn ho).reindex (Fintype.equivFin ι).symm, ?_⟩
  intro j
  rw [OrthonormalBasis.reindex_apply]
  have e := hi.subordinateOrthonormalBasis_subordinate hn (Fintype.equivFin ι j) ho
  exact ⟨_, _, mem_eigenspace_iff.mp e.1, mem_eigenspace_iff.mp e.2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem unitary_basis (M : Matrix ι ι ℂ) (hm : M ∈ unitaryGroup ι ℂ) :
    ∃ b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∀ j, ∃ z : ℂ,
      M *ᵥ (b j).ofLp = z • (b j).ofLp := by
  let A := M + Mᴴ
  let B := Complex.I • (M - Mᴴ)
  have h₁ : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hm
  have h₂ : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
  have ha : A.IsHermitian := by
    change (M + Mᴴ)ᴴ = M + Mᴴ
    simp [add_comm]
  have hb : B.IsHermitian := by
    change (Complex.I • (M - Mᴴ))ᴴ = Complex.I • (M - Mᴴ)
    simp [neg_smul, ← smul_neg]
  have hab : Commute A B := by
    change A * B = B * A
    unfold A B
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_add, h₁, h₂]
    abel
  have hM : M = (1 / 2 : ℂ) • (A - Complex.I • B) := by
    simp only [B, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, A]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hab' : Commute (toEuclideanLin A) (toEuclideanLin B) :=
    hab.map (Matrix.toLpLinAlgEquiv 2)
  obtain ⟨b, e⟩ := joint_basis (Matrix.isSymmetric_toEuclideanLin_iff.mpr ha)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hb) hab' (ι := ι) finrank_euclideanSpace
  refine ⟨b, fun j => ?_⟩
  obtain ⟨a,c,ea,ec⟩ := e j
  refine ⟨(1 / 2 : ℂ) * (a - Complex.I * c), ?_⟩
  have e' : toEuclideanLin M (b j) = ((1 / 2 : ℂ) * (a - Complex.I * c)) • b j := by
    rw [hM, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, ea, ec, smul_smul, ← sub_smul, smul_smul]
  exact congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp) e'

/-- A unitary matrix admits an orthonormal eigenbasis with principal eigenangles.
No simplicity or continuity of eigenvalues is required. -/
theorem unitary_spectrum (M : Matrix ι ι ℂ) (hm : M ∈ unitaryGroup ι ℂ) :
    ∃ (U : Matrix ι ι ℂ) (θ : ι → ℝ), U ∈ unitaryGroup ι ℂ ∧
      Uᴴ * M * U = Matrix.diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)) ∧
      ∀ i, θ i ∈ Set.Icc (-π) π := by
  obtain ⟨b,hb⟩ := unitary_basis M hm
  choose z hz using hb
  let U := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hu : U ∈ unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have e : M * U = U * diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hz j) i
  have hd : Uᴴ * M * U = diagonal z := by
    have huu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, huu, Matrix.one_mul]
  have hdu : diagonal z ∈ unitaryGroup ι ℂ := by
    rw [← hd]
    have hu' : Uᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hu
    exact (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hu' hm) hu
  have hn (i : ι) : ‖z i‖ = 1 := by
    have hi := congrArg (fun A : Matrix ι ι ℂ => (A i i).re)
      (Matrix.mem_unitaryGroup_iff.mp hdu)
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_mul,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Matrix.one_apply_eq, Complex.one_re] at hi
    nlinarith [norm_nonneg (z i)]
  refine ⟨U, fun i => (z i).arg, hu, hd.trans ?_, fun i =>
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
  congr 1
  funext i
  simpa only [hn, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I (z i)).symm

end
end FourierLowerBound.V2
