module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A one-coordinate phase perturbation is affine at the determinant level.
For a unitary word this affine polynomial has no zeros on the closed unit
disk whenever the radial variable z has modulus strictly less than one. -/
namespace FourierLowerBound.V2
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiply coordinate j by ζ and fix every other coordinate. -/
noncomputable def shiftDiag (j : ι) (ζ : ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => if i = j then ζ else 1)

theorem shift_affine (W : Matrix ι ι ℂ) (z : ℂ) (j : ι) :
    ∃ a b : ℂ, ∀ ζ : ℂ, (1 - z • (W * shiftDiag j ζ)).det = a + b * ζ := by
  let A : Matrix ι ι ℂ := 1 - z • W
  let c : ι → ℂ := fun i => (1 : Matrix ι ι ℂ) i j
  let d : ι → ℂ := fun i => -(z * W i j)
  refine ⟨(A.updateCol j c).det, (A.updateCol j d).det, ?_⟩
  intro ζ
  have he : 1 - z • (W * shiftDiag j ζ) = A.updateCol j (c + ζ • d) := by
    ext i l
    by_cases h : l = j
    · subst l
      simp only [shiftDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
        ↓reduceIte, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, d]
      ring
    · simp [shiftDiag, A, Matrix.mul_diagonal, h]
  rw [he, det_updateCol_add, det_updateCol_smul, mul_comm ζ]

open scoped Matrix.Norms.L2Operator in
theorem shift_det_ne_zero (W : Matrix ι ι ℂ) (hw : W ∈ unitaryGroup ι ℂ)
    (z : ℂ) (hz : ‖z‖ < 1) (j : ι) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
    (1 - z • (W * shiftDiag j ζ)).det ≠ 0 := by
  have hdiag : ‖shiftDiag j ζ‖ ≤ 1 := by
    rw [shiftDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hi : i = j <;> simp [hi, hζ]
  have hw' : ‖W * shiftDiag j ζ‖ = ‖shiftDiag j ζ‖ :=
    CStarRing.norm_coe_unitary_mul (⟨W, hw⟩ : unitary (Matrix ι ι ℂ)) _
  have hlt : ‖z • (W * shiftDiag j ζ)‖ < 1 := by
    rw [norm_smul, hw']
    exact (mul_le_of_le_one_right (norm_nonneg z) hdiag).trans_lt hz
  have hu : IsUnit (1 - z • (W * shiftDiag j ζ)) := (Units.oneSub _ hlt).isUnit
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem shift_det (W : Matrix ι ι ℂ) (hw : W ∈ unitaryGroup ι ℂ)
    (z : ℂ) (hz : ‖z‖ < 1) (j : ι) :
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ ∀ ζ : ℂ, (1 - z • (W * shiftDiag j ζ)).det = a + b * ζ := by
  obtain ⟨a, b, hab⟩ := shift_affine W z j
  refine ⟨a, b, ?_, hab⟩
  have hn (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : a + b * ζ ≠ 0 := by
    rw [← hab]
    exact shift_det_ne_zero W hw z hz j ζ hζ
  have ha : a ≠ 0 := by simpa using hn 0 (by simp)
  by_cases hb : b = 0
  · rw [hb, norm_zero]
    exact norm_pos_iff.mpr ha
  by_contra! hba
  have h : ‖-a / b‖ ≤ 1 := by
    rw [norm_div, norm_neg]
    exact (div_le_one (norm_pos_iff.mpr hb)).mpr hba
  exact hn (-a / b) h (by field_simp; ring)

/-- The characteristic factorization with the chosen sign and ordering. -/
theorem diagonalized_det (W U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (eigs : ι → ℂ) (h : W = U * Matrix.diagonal eigs * Uᴴ) (z : ℂ) :
    (1 - z • W).det = ∏ j, (1 - z * eigs j) := by
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have he : 1 - z • W = U * (1 - z • Matrix.diagonal eigs) * Uᴴ := by
    rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu, Matrix.mul_smul, Matrix.smul_mul]
  have hs : 1 - z • Matrix.diagonal eigs = Matrix.diagonal (fun i => 1 - z * eigs i) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    rfl
  rw [he, hs, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hu, det_one, one_mul]

end FourierLowerBound.V2
