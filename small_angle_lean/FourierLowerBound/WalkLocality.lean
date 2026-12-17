module

public import FourierLowerBound.WalkRows
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

/-!
# The finite estimate in the locality lemma

Here `mode` is the finite expression in Section 5.2. Identifying the Fourier
coefficient of the spectral score with this expression is a separate analytic
claim. Since S = -i G, the two factors of -i give the minus sign in `mode`.
-/

namespace FourierLowerBound.Walk
open PowerSeries
open scoped Matrix
noncomputable section

/-- Positive-frequency weights of the odd sine expansion with the
imaginary unit removed. -/
def oddWeight (p : ℕ) : ℝ :=
  if p % 2 = 1 then (2 / Real.pi) * (1 / (p : ℝ)) else 0

/-- Parseval constant for the positive frequencies, via the Basel sum. -/
theorem weight_squares : HasSum (fun p => (oddWeight p)^2) (1/2 : ℝ) := by
  let f := fun p : ℕ => 1 / (p : ℝ)^2
  have heven : HasSum (fun k : ℕ => f (2*k)) ((1/4 : ℝ) * (Real.pi^2/6)) := by
    apply (hasSum_zeta_two.mul_left (1/4 : ℝ)).congr_fun
    intro x
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv_rev]
    ring
  have hs : Summable (fun k : ℕ => f (2*k+1)) := by
    exact hasSum_zeta_two.summable.comp_injective
      (i := fun k : ℕ => 2*k+1) (by intro i j hij; dsimp at hij; omega)
  have hsum := (HasSum.even_add_odd (f := f) heven hs.hasSum).unique hasSum_zeta_two
  have hodd : HasSum (fun k : ℕ => f (2*k+1)) (Real.pi^2/8) := by
    have heq : ∑' k : ℕ, f (2*k+1) = Real.pi^2/8 := by linarith
    exact heq ▸ hs.hasSum
  rw [show (1/2 : ℝ) = 0 + (2 / Real.pi)^2 * (Real.pi^2/8) by
    have hp := Real.pi_pos
    field_simp
    ring]
  apply HasSum.even_add_odd
  · simp [oddWeight]
  · apply (hodd.mul_left ((2 / Real.pi)^2)).congr_fun
    intro x
    simp [oddWeight, f, mul_pow, div_pow]

theorem weight_energy (ℓ : ℕ) :
    (∑ p ∈ Finset.range (ℓ+1), (oddWeight p)^2) ≤ (1/2 : ℝ) := by
  rw [← weight_squares.tsum_eq]
  exact weight_squares.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (e : κ ↪ ι)

/-- The real weighted matrix whose entries are multiplied by -i in R_ℓ. -/
def weighted (ℓ : ℕ) : Matrix κ κ ℝ :=
  Matrix.of fun i j => ∑ p ∈ Finset.range (ℓ+1),
    oddWeight p * coeff ℓ (transfer A B (readout e) ^ p) i j

/-- The normalized signed trace in the finite coefficient formula. -/
def mode (G : Matrix κ κ ℝ) (ℓ : ℕ) : ℝ :=
  -(weighted A B e ℓ * G).trace / (Fintype.card κ : ℝ)

theorem weighted_energy (hA : A * (readout e)ᵀ = 0)
    (hrow : A * Aᵀ + B * Bᵀ = 1) (ℓ : ℕ) (i : κ) :
    ∑ j, (weighted A B e ℓ i j)^2 ≤ (1/2 : ℝ) := by
  let b := fun (p : ℕ) (j : κ) => coeff ℓ (transfer A B (readout e) ^ p) i j
  calc
    ∑ j, (weighted A B e ℓ i j)^2 ≤
        ∑ j, (1/2 : ℝ) * ∑ p ∈ Finset.range (ℓ+1), (b p j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (ℓ+1)) oddWeight
        (fun p => b p j)).trans (mul_le_mul_of_nonneg_right (weight_energy ℓ)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ 1/2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_of_le_one_right (by norm_num) (joint_energy A B e hA hrow ℓ i)

private theorem scale_sq (k u : ℕ) (hu : u ≤ k) :
    (1/2 : ℝ) * (2^(k-u) * (1 / (2:ℝ)^k)) = ((1 / Real.sqrt 2)^(u+1))^2 := by
  have ht : (2:ℝ)^k = 2^(k-u) * 2^u := by rw [← pow_add, Nat.sub_add_cancel hu]
  rw [ht, ← pow_mul, Nat.mul_comm (u+1) 2, pow_mul, div_pow, Real.sq_sqrt (by norm_num),
      one_pow, div_pow, one_pow, pow_succ]
  field_simp

/-- Each diagonal term satisfies the sharp locality estimate before averaging. -/
theorem diag_bound (hA : A * (readout e)ᵀ = 0) (hrow : A * Aᵀ + B * Bᵀ = 1)
    (edges : ι → Finset ι) (hdeg : ∀ i, (edges i).card ≤ 2)
    (he : ∀ i j, j ∉ edges i → A i j = 0 ∧ (B * readout e) i j = 0)
    (G : Matrix κ κ ℝ) (k : ℕ) (hG : ∀ i j, (G i j)^2 ≤ 1 / (2 : ℝ)^k)
    (u : ℕ) (hu : u ≤ k) (i : κ) :
    |(weighted A B e (k-u) * G) i i| ≤ (1 / Real.sqrt 2)^(u+1) := by
  obtain ⟨J, hJ, hs⟩ := joint_support A B e hA edges hdeg he (k-u) i
  let f := fun j => weighted A B e (k-u) i j
  let g := fun j => G j i
  have hz (j : κ) (hj : j ∉ J) : f j = 0 := by
    simp [f, weighted, fun p => hs p j hj]
  have hf : ∑ j ∈ J, (f j)^2 ≤ (1/2 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun _ _ _ => sq_nonneg _)).trans (weighted_energy A B e hA hrow (k-u) i)
  have hg : ∑ j ∈ J, (g j)^2 ≤ 2^(k-u) * (1 / (2:ℝ)^k) := by
    have hc : (J.card : ℝ) ≤ (2:ℝ)^(k-u) := by exact_mod_cast hJ
    have h := Finset.sum_le_card_nsmul J (fun j => (g j)^2) (1/(2:ℝ)^k) (fun j _ => hG j i)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hsqr := (Finset.sum_mul_sq_le_sq_mul_sq J f g).trans
    (mul_le_mul hf hg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))
  rw [scale_sq k u hu] at hsqr
  rw [Matrix.mul_apply]
  change |∑ j, f j * g j| ≤ _
  have hsum : ∑ j ∈ J, f j * g j = ∑ j, f j * g j :=
    Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [hz j hj, zero_mul])
  rw [← hsum]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact hsqr)

/-- Finite part of the locality lemma at frequency k-u, for the normalized
Walsh entry scale. No lower bound on the dimension is needed. -/
theorem mode_bound (hA : A * (readout e)ᵀ = 0) (hrow : A * Aᵀ + B * Bᵀ = 1)
    (edges : ι → Finset ι) (hdeg : ∀ i, (edges i).card ≤ 2)
    (he : ∀ i j, j ∉ edges i → A i j = 0 ∧ (B * readout e) i j = 0)
    (G : Matrix κ κ ℝ) (k : ℕ) (hG : ∀ i j, (G i j)^2 ≤ 1 / (2 : ℝ)^k)
    (u : ℕ) (hu : u ≤ k) :
    |mode A B e G (k-u)| ≤ (1 / Real.sqrt 2)^(u+1) := by
  rw [mode, abs_div, abs_neg, Nat.abs_cast, Matrix.trace]
  by_cases hk : Fintype.card κ = 0
  · rw [hk, Nat.cast_zero, div_zero]
    positivity
  have hn : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  apply (div_le_iff₀ hn).mpr
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [mul_comm]
  simpa only [Finset.card_univ, nsmul_eq_mul, Matrix.diag_apply] using
    (Finset.sum_le_card_nsmul Finset.univ
      (fun i : κ => |(weighted A B e (k-u) * G) i i|) ((1 / Real.sqrt 2)^(u+1))
      (fun i _ => diag_bound A B e hA hrow edges hdeg he G k hG u hu i))

end
end FourierLowerBound.Walk
