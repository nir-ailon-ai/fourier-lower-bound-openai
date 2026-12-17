module

public import FourierLowerBound.PerturbCore
public import Mathlib.Basic.Real.Sign

@[expose] public section
namespace FourierLowerBound.V2
open Real Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem adj_unitary {A : Matrix ι ι ℂ} (h : A ∈ unitaryGroup ι ℂ) :
    Aᴴ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp h)

private theorem row_norm {A : Matrix ι ι ℂ} (ha : A ∈ unitaryGroup ι ℂ)
    (i : ι) : (∑ j, ‖A i j‖ ^ 2) = 1 := by
  have e := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (Matrix.mem_unitaryGroup_iff.mp ha)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using e

private theorem col_norm {A : Matrix ι ι ℂ} (ha : A ∈ unitaryGroup ι ℂ)
    (i : ι) : (∑ j, ‖A j i‖ ^ 2) = 1 := by
  simpa [Matrix.conjTranspose_apply] using (row_norm (adj_unitary ha) i)

private theorem sign_test (f : ι → ℝ) :
    TraceTest (diagonal (fun i => (Real.sign (f i) : ℂ))) := by
  intro A hA B hB i
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, (‖A i j‖^2 + ‖B j i‖^2) * (1/2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_diagonal, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h : |Real.sign (f j)| ≤ 1 := by
        rcases Real.sign_apply_eq (f j) with h|h|h <;> rw [h] <;> norm_num
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) h) (norm_nonneg _))
      nlinarith only [sq_nonneg (‖A i j‖ - ‖B j i‖)]
    _ = 1 := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, row_norm hA, col_norm hB]
      norm_num

private theorem conj_test (X U : Matrix ι ι ℂ) (hx : TraceTest X) (hu : U ∈ unitaryGroup ι ℂ) :
    TraceTest (U * X * Uᴴ) := by
  intro A ha B hb i
  have h := hx _ ((unitaryGroup ι ℂ).mul_mem ha hu) _
    ((unitaryGroup ι ℂ).mul_mem (adj_unitary hu) hb) i
  simpa only [Matrix.mul_assoc] using h

omit [DecidableEq ι] in
private theorem conj_pairing (X U A : Matrix ι ι ℂ) :
    trace (U * X * Uᴴ * A) = trace (X * (Uᴴ * A * U)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
private theorem diagonal_of_hermitian (X : Matrix ι ι ℂ) (hx : Xᴴ = X) (i : ι) :
    (X i i).im = 0 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => (A i i).im) hx
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  linarith

private theorem sign_max {x y : ℝ} (hy : |y| ≤ 1) : y * x ≤ Real.sign x * x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [Real.sign_of_neg h]
    exact mul_le_mul_of_nonpos_right (abs_le.mp hy).1 h.le
  · simp [h]
  · rw [Real.sign_of_pos h]
    exact mul_le_mul_of_nonneg_right (abs_le.mp hy).2 h.le

private theorem sign_optimal (X U M : Matrix ι ι ℂ) (θ : ι → ℝ)
    (hX : X ∈ unitaryGroup ι ℂ) (hx : Xᴴ = X) (hu : U ∈ unitaryGroup ι ℂ)
    (hd : Uᴴ * M * U = diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I))) :
    (trace (X * M)).im ≤
      (trace (U * diagonal (fun i => (Real.sign (sin (θ i)) : ℂ)) * Uᴴ * M)).im := by
  have hU : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  have e : U * (Uᴴ * X * U) * Uᴴ = X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h₀ : (Uᴴ * X * U)ᴴ = Uᴴ * X * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hx, Matrix.mul_assoc]
  have h₁ := (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem (adj_unitary hu) hX) hu
  conv_lhs => rw [← e, conj_pairing, hd]
  rw [conj_pairing, hd]
  simp only [trace, diag_apply, Complex.im_sum, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
  apply Finset.sum_le_sum
  intro i _
  simp only [diagonal_of_hermitian _ h₀ i, zero_mul, add_zero]
  exact sign_max ((Complex.abs_re_le_norm _).trans (unitary_diagonal_bound _ h₁ i))


/-- In a unitary eigenbasis of the actual tagged word, the centered score
provides the spectral maximizer used in the perturbation bound. Zero sines
are assigned sign zero. No continuity of the eigenbasis is required. -/
theorem core_of_eigenbasis (k : ℕ) (α : ℝ) (gs : List (GivensGate (PhysicalIndex k)))
    (D : ℝ → ℝ) (a θ : ℝ → PhysicalIndex k → ℝ) (U : ℝ → PMat k)
    (hu : ∀ t, U t ∈ Matrix.unitaryGroup _ ℂ)
    (he : ∀ t, (U t)ᴴ * phasedWord t gs * U t =
      Matrix.diagonal (fun i => Complex.exp ((θ t i : ℂ) * Complex.I)))
    (ha : ∀ t i, a t i = (((U t)ᴴ * targetSign k * U t) i i).re)
    (hD : ∀ t, D t = (∑ i, a t i * Real.sign (sin (θ t i))) /
      (Fintype.card (PhysicalIndex k) : ℝ)) : CoreData k α gs D := by
  intro t
  let d : PhysicalIndex k → ℂ := fun i => (Real.sign (sin (θ t i)) : ℂ)
  refine ⟨U t * diagonal d * (U t)ᴴ, ?_, conj_test _ _ (sign_test (fun i => sin (θ t i))) (hu t),
    ?_, sign_optimal _ _ _ (θ t) (targetSign_unitary k) (targetSign_star k) (hu t) (he t)⟩
  · have hstar : star d = d := by funext i; simp [d]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diagonal_conjTranspose,
      hstar, Matrix.mul_assoc]
  · have hcard : (Fintype.card (PhysicalIndex k) : ℝ) = width k := by
      simp [PhysicalIndex, WalshIndex, width, two_mul]
    rw [hD, hcard, mul_div_cancel₀ _ (width_pos k).ne', conj_pairing]
    simp only [trace, diag_apply, Matrix.diagonal_mul, Complex.re_sum, d,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha, mul_comm]

end
end FourierLowerBound.V2
