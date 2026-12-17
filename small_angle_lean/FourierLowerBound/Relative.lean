module

public import FourierLowerBound.PerturbCore

/-! The endpoint comparison of two quadratic forms for the tagged circuit. -/
@[expose] public section
namespace FourierLowerBound.V2
open Matrix Real
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem swap_re (x y : ι → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]

omit [DecidableEq ι] in
private theorem swap_herm_re {S : Matrix ι ι ℂ} (hs : Sᴴ = S) (x y : ι → ℂ) :
    (star x ⬝ᵥ S *ᵥ y).re = (star y ⬝ᵥ S *ᵥ x).re := by
  rw [swap_re, Matrix.star_mulVec, hs, ← Matrix.dotProduct_mulVec]

theorem unitary_dot_preserved {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ)
    (x y : ι → ℂ) : star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  have e : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, e,
    Matrix.one_mulVec]

theorem unitary_quadratic_le {S : Matrix ι ι ℂ} (hs : S ∈ unitaryGroup ι ℂ)
    (x : ι → ℂ) : (star x ⬝ᵥ S *ᵥ x).re ≤ (star x ⬝ᵥ x).re := by
  have pos (y : ι → ℂ) : 0 ≤ (star y ⬝ᵥ y).re := by
    rw [dotProduct, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact sq_nonneg _
  have h := pos (x - S *ᵥ x)
  simp only [star_sub, sub_dotProduct, dotProduct_sub, unitary_dot_preserved hs,
    Complex.sub_re, swap_re (S *ᵥ x) x] at h
  linarith

private theorem unitary_adj_mem {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ) :
    Uᴴ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hu

private theorem target_sq (k : ℕ) : targetSign k * targetSign k = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (targetSign_unitary k)
  rwa [Matrix.star_eq_conjTranspose, targetSign_star] at h

private theorem target_adjoint {k : ℕ} {α : ℝ}
    {gs : List (GivensGate (PhysicalIndex k))} (hc : ComputesTarget k α gs) :
    (phasedWord 0 gs)ᴴ = (cos α : ℂ) • (1 : PMat k) -
      (Complex.I * sin α) • targetSign k := by
  rw [untagged_eq hc, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, targetSign_star]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, sub_eq_add_neg, neg_smul]

private theorem target_commute {k : ℕ} {α : ℝ}
    {gs : List (GivensGate (PhysicalIndex k))} (hc : ComputesTarget k α gs) :
    targetSign k * (phasedWord 0 gs)ᴴ = (phasedWord 0 gs)ᴴ * targetSign k := by
  rw [target_adjoint hc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Identity (E), with u = M_t v and z = Uᴴu. In fact the identity holds for arbitrary u. -/
theorem relative_identity {k : ℕ} {α : ℝ} (ha : 0 < α) (ha' : α ≤ π/4)
    {gs : List (GivensGate (PhysicalIndex k))} (hc : ComputesTarget k α gs)
    (v u : PhysicalIndex k → ℂ) :
    let z := (phasedWord 0 gs)ᴴ *ᵥ u
    let τ := sin α / (1 + cos α)
    2 * (star v ⬝ᵥ u).im - τ * (star (v + u) ⬝ᵥ targetSign k *ᵥ (v + u)).re =
      2 * (star v ⬝ᵥ z).im - τ * (star (z - v) ⬝ᵥ targetSign k *ᵥ (z - v)).re := by
  let z := (phasedWord 0 gs)ᴴ *ᵥ u
  let S := targetSign k
  let τ := sin α / (1 + cos α)
  have hcpos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hτ₁ : τ * (1 + cos α) = sin α := div_mul_cancel₀ _ (by positivity)
  have hτ₂ : τ * sin α = 1 - cos α := by
    unfold τ
    field_simp
    nlinarith only [sin_sq_add_cos_sq α]
  have e₁ : (star z ⬝ᵥ S *ᵥ z) = (star u ⬝ᵥ S *ᵥ u) := by
    unfold z S
    rw [Matrix.mulVec_mulVec u (targetSign k), target_commute hc, ← Matrix.mulVec_mulVec,
      unitary_dot_preserved (unitary_adj_mem (phasedWord_unitary 0 gs))]
  have e₂ : (star v ⬝ᵥ z).im = cos α * (star v ⬝ᵥ u).im -
      sin α * (star v ⬝ᵥ S *ᵥ u).re := by
    unfold z S
    rw [target_adjoint hc, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have e₃ : (star v ⬝ᵥ S *ᵥ z).re = cos α * (star v ⬝ᵥ S *ᵥ u).re +
      sin α * (star v ⬝ᵥ u).im := by
    unfold z S
    rw [target_adjoint hc, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, target_sq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hs : Sᴴ = S := targetSign_star k
  change 2 * (star v ⬝ᵥ u).im - τ * (star (v + u) ⬝ᵥ S *ᵥ (v + u)).re =
    2 * (star v ⬝ᵥ z).im - τ * (star (z - v) ⬝ᵥ S *ᵥ (z - v)).re
  simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re,
    e₁, e₂, swap_herm_re hs u v, swap_herm_re hs z v, e₃]
  linear_combination -2 * (star v ⬝ᵥ S *ᵥ u).re * hτ₁ - 2 * (star v ⬝ᵥ u).im * hτ₂

/-- A direction whose relative phase form is positive and whose absolute
imaginary form is nonpositive gives a strictly negative direction for the target sign. -/
theorem relative_negative (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gs : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gs) (t : ℝ)
    (v : PhysicalIndex k → ℂ) (hm : (star v ⬝ᵥ phasedWord t gs *ᵥ v).im ≤ 0)
    (hp : let V := (phasedWord 0 gs)ᴴ * phasedWord t gs
          0 < (star v ⬝ᵥ V *ᵥ v).im - (sin α / (1 + cos α)) *
            ((star v ⬝ᵥ v).re - (star v ⬝ᵥ V *ᵥ v).re)) :
    let y := v + phasedWord t gs *ᵥ v
    (star y ⬝ᵥ targetSign k *ᵥ y).re < 0 := by
  let u := phasedWord t gs *ᵥ v
  let z := (phasedWord 0 gs)ᴴ *ᵥ u
  let τ := sin α / (1 + cos α)
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hτ : 0 < τ := by unfold τ; positivity
  have hn : star z ⬝ᵥ z = star v ⬝ᵥ v := by
    unfold z u
    rw [unitary_dot_preserved (unitary_adj_mem (phasedWord_unitary 0 gs)),
      unitary_dot_preserved (phasedWord_unitary t gs)]
  have hw : (star (z - v) ⬝ᵥ (z - v)).re = 2 * ((star v ⬝ᵥ v).re - (star v ⬝ᵥ z).re) := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hn, swap_re z v]
    ring
  have hle := unitary_quadratic_le (targetSign_unitary k) (z - v)
  rw [hw] at hle
  have hpair : 0 < (star v ⬝ᵥ z).im - τ * ((star v ⬝ᵥ v).re - (star v ⬝ᵥ z).re) := by
    unfold z u
    rw [Matrix.mulVec_mulVec]
    exact hp
  have he := relative_identity ha ha' hc v u
  have hm' : (star v ⬝ᵥ u).im ≤ 0 := hm
  change (star (v + u) ⬝ᵥ targetSign k *ᵥ (v + u)).re < 0
  apply (mul_lt_mul_iff_right₀ hτ).mp
  rw [mul_zero]
  change 2 * (star v ⬝ᵥ u).im - τ * (star (v + u) ⬝ᵥ targetSign k *ᵥ (v + u)).re =
    2 * (star v ⬝ᵥ z).im - τ * (star (z - v) ⬝ᵥ targetSign k *ᵥ (z - v)).re at he
  linarith only [he, hm', hpair, mul_le_mul_of_nonneg_left hle hτ.le]

end
end FourierLowerBound.V2
