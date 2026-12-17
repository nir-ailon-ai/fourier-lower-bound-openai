module

public import FourierLowerBound.FixedSpectrum
public import FourierLowerBound.Current

@[expose] public section

namespace FourierLowerBound.V2.Fixed
open Matrix Real
noncomputable section

/-- A subspace of lower-half-plane eigenvectors can lose at most
one dimension for each forbidden direction. This includes eigenvalues
at −1. We never apply a global inverse of I + M. -/
theorem lower_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M S U B : Matrix ι ι ℂ) (θ : ι → ℝ)
    (hu : U ∈ unitaryGroup _ ℂ) (hs : Sᴴ * S = 1)
    (he : Uᴴ * M * U = diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)))
    (bad : Finset ι)
    (hneg : ∀ v : ι → ℂ, v ≠ 0 → (star v ⬝ᵥ M *ᵥ v).im ≤ 0 →
      (∀ i ∈ bad, (Bᴴ *ᵥ v) i = 0) →
      (star (v + M *ᵥ v) ⬝ᵥ S *ᵥ (v + M *ᵥ v)).re < 0)
    (L : Finset ι) (hL : ∀ i ∈ L, sin (θ i) ≤ 0) :
    ∑ i ∈ L, ((Uᴴ * S * U) i i).re ≤ (bad.card : ℝ) := by
  let P := U.submatrix id (fun i : L => i.val)
  let R := (Bᴴ * P).submatrix (fun i : bad => i.val) id
  let d := fun i : L => Complex.exp ((θ i.val : ℂ) * Complex.I)
  let N := 1 + diagonal d
  obtain ⟨hp, he'⟩ := spectral_columns M U θ hu he (fun i : L => i.val) Subtype.val_injective
  have htrace : (Matrix.trace (Pᴴ * S * P)).re = ∑ i ∈ L, ((Uᴴ * S * U) i i).re := by
    rw [Matrix.trace, Complex.re_sum, ← Finset.sum_attach L (fun i => ((Uᴴ * S * U) i i).re)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, submatrix_apply, id_eq]
  rw [← htrace, ← Fintype.card_coe]
  apply compression_le P hp S hs N R
  intro x hx hx'
  have hne : P *ᵥ x ≠ 0 := by
    intro h
    have hz := congrArg (fun v => Pᴴ *ᵥ v) h
    change Pᴴ *ᵥ P *ᵥ x = Pᴴ *ᵥ (0 : ι → ℂ) at hz
    rw [Matrix.mulVec_mulVec, show Pᴴ * P = 1 from hp, Matrix.one_mulVec, Matrix.mulVec_zero] at hz
    exact hx' hz
  have hm : (star (P *ᵥ x) ⬝ᵥ M *ᵥ (P *ᵥ x)).im ≤ 0 := by
    rw [eigen_form M P (fun i : L => θ i.val) hp he' x, Complex.im_sum]
    apply Finset.sum_nonpos
    intro i _
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im]
    exact mul_nonpos_of_nonpos_of_nonneg (hL i.val i.property) (sq_nonneg _)
  have hb (i : ι) (hi : i ∈ bad) : (Bᴴ *ᵥ P *ᵥ x) i = 0 := by
    rw [Matrix.mulVec_mulVec]
    exact congrFun hx (⟨i,hi⟩ : bad)
  have hN : P *ᵥ N *ᵥ x = P *ᵥ x + M *ᵥ P *ᵥ x := by
    change P *ᵥ (1 + diagonal d) *ᵥ x = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, show M * P = P * diagonal d from he']
  rw [hN]
  exact hneg _ hne hm hb

theorem signed_sum {ι : Type*} [Fintype ι] (a θ : ι → ℝ) (hz : ∑ i, a i = 0) (r : ℝ)
    (hb : ∀ L : Finset ι, (∀ i ∈ L, sin (θ i) ≤ 0) → ∑ i ∈ L, a i ≤ r) :
    -2*r ≤ ∑ i, a i * Real.sign (sin (θ i)) := by
  have h₁ := hb (Finset.univ.filter (fun i => sin (θ i) < 0))
    (fun _ hi => (Finset.mem_filter.mp hi).2.le)
  have h₂ := hb (Finset.univ.filter (fun i => sin (θ i) ≤ 0))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_filter] at h₁ h₂
  have e (i : ι) : a i * Real.sign (sin (θ i)) =
      a i - (if sin (θ i) < 0 then a i else 0) - (if sin (θ i) ≤ 0 then a i else 0) := by
    rcases lt_trichotomy (sin (θ i)) 0 with h|h|h
    · simp [Real.sign_of_neg h, h, h.le]
    · simp [h]
    · simp [Real.sign_of_pos h, h.not_gt, h.not_ge]
  simp_rw [e, Finset.sum_sub_distrib, hz]
  linarith only [h₁,h₂]

theorem trace_zero (k : ℕ) (U : PMat k) (hu : U ∈ unitaryGroup _ ℂ) :
    ∑ i, ((Uᴴ * targetSign k * U) i i).re = 0 := by
  have hz : Matrix.trace (targetSign k) = 0 := by
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    simp [targetSign, target_diagonal]
  have he := trace_mul_cycle Uᴴ (targetSign k) U
  rw [show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hu, Matrix.one_mul, hz] at he
  simpa only [Matrix.trace, Complex.re_sum, diag_apply, Complex.zero_re] using
    congrArg Complex.re he

end
end FourierLowerBound.V2.Fixed
