module

public import FourierLowerBound.TraceImage

@[expose] public section

/-! Quadratic forms on the two endpoint eigenspaces. All arguments are
pointwise at one time; eigenvalue multiplicities need no special handling. -/
namespace FourierLowerBound.V2.Fixed
open Matrix Real
noncomputable section

theorem positive_coeff {α h : ℝ} (ha : 0 < α) (ha' : α ≤ π/4)
    (hh : 0 < h) (hh' : h < π-α) :
    0 < sin h - sin α / (1 + cos α) * (1 - cos h) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < h/2 by linarith)
    (show h/2 < π by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (x := α/2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hc' := cos_pos_of_mem_Ioo (x := h/2 + α/2) ⟨by linarith [pi_pos], by linarith⟩
  have hcos := cos_pos_of_mem_Ioo (x := α) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have d : 0 < 1 + cos α := by positivity
  rw [div_mul_eq_mul_div, sub_div' d.ne', div_pos_iff_of_pos_right d]
  have e : sin h * (1 + cos α) - sin α * (1 - cos h) =
      4 * sin (h/2) * cos (α/2) * cos (h/2 + α/2) := by
    nth_rw 1 [← mul_div_cancel₀ h (by norm_num : (2:ℝ) ≠ 0)]
    rw [sin_two_mul,
      show cos h = 1-2*sin (h/2)^2 by
        simpa only [show 2 * (h/2) = h by ring] using (cos_two_mul_eq_one_sub (h/2)),
      show sin α = 2*sin (α/2)*cos (α/2) by
        simpa only [show 2 * (α/2) = α by ring] using (sin_two_mul (α/2)),
      show cos α = 2*cos (α/2)^2-1 by
        simpa only [show 2 * (α/2) = α by ring] using (cos_two_mul (α/2)), cos_add]
    ring
  rw [e]
  positivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem spectral_columns (M U : Matrix ι ι ℂ) (θ : ι → ℝ)
    (hu : U ∈ unitaryGroup _ ℂ)
    (he : Uᴴ * M * U = diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)))
    (f : κ → ι) (hf : Function.Injective f) :
    (U.submatrix id f)ᴴ * U.submatrix id f = 1 ∧
    M * U.submatrix id f =
      U.submatrix id f * diagonal (fun i => Complex.exp ((θ (f i) : ℂ) * Complex.I)) := by
  have h₁ : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have h₂ : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have he' : M * U = U * diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)) := by
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  constructor
  · rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      h₁, Matrix.submatrix_one f hf]
  · ext i j
    rw [Matrix.mul_diagonal]
    change (M * U) i (f j) = U i (f j) * _
    rw [he', Matrix.mul_diagonal]

omit [DecidableEq ι] in
theorem eigen_form (M : Matrix ι ι ℂ) (P : Matrix ι κ ℂ) (θ : κ → ℝ)
    (hp : Pᴴ * P = 1)
    (he : M * P = P * diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)))
    (x : κ → ℂ) :
    star (P *ᵥ x) ⬝ᵥ M *ᵥ (P *ᵥ x) =
      ∑ i, Complex.exp ((θ i : ℂ) * Complex.I) * (‖x i‖ ^ 2 : ℝ) := by
  rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, preserve P hp, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal, mul_left_comm, Pi.star_apply, Complex.star_def,
    mul_comm _ (x i), Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem positive_form (V U : Matrix ι ι ℂ) (γ : ι → ℝ)
    (hu : U ∈ unitaryGroup _ ℂ) (hγ : ∀ i, 0 ≤ γ i) (t : ℝ) (ht : 0 < t)
    (he : Uᴴ * V * U = diagonal (fun i => Complex.exp (((γ i+t : ℝ) : ℂ) * Complex.I)))
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ π/4) (v : ι → ℂ) (hv : v ≠ 0)
    (hg : ∀ i, π-α-t ≤ γ i → (Uᴴ *ᵥ v) i = 0) :
    0 < (star v ⬝ᵥ V *ᵥ v).im - sin α / (1 + cos α) *
      ((star v ⬝ᵥ v).re - (star v ⬝ᵥ V *ᵥ v).re) := by
  let x := Uᴴ *ᵥ v
  have hx : U *ᵥ x = v := by
    rw [show x = Uᴴ *ᵥ v from rfl, Matrix.mulVec_mulVec,
      show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hu, Matrix.one_mulVec]
  have hne : x ≠ 0 := by intro e; rw [e, Matrix.mulVec_zero] at hx; exact hv hx.symm
  have h₁ : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have h₂ : V * U = U * diagonal (fun i => Complex.exp (((γ i+t : ℝ) : ℂ) * Complex.I)) := by
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hu, Matrix.one_mul]
  rw [← hx, eigen_form V U (fun i => γ i+t) h₁ h₂, preserve U h₁, size_eq,
    Complex.im_sum, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re,
    mul_zero, zero_add, sub_zero, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  have hpos (i : ι) (hi : x i ≠ 0) :
      0 < sin (γ i+t) * ‖x i‖ ^ 2 - sin α / (1 + cos α) *
          (‖x i‖ ^ 2 - cos (γ i+t) * ‖x i‖ ^ 2) := by
    have hc := positive_coeff ha ha' (show 0 < γ i+t by linarith [hγ i])
      (by linarith [lt_of_not_ge (mt (hg i) hi)])
    convert mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)) using 1
    ring
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : x i = 0
    · simp [hi]
    exact (hpos i hi).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ _, hpos i hi⟩

end
end FourierLowerBound.V2.Fixed
