module

public import FourierLowerBound.CircuitCost
public import FourierLowerBound.WalkLocality
public import FourierLowerBound.Walsh
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The finite locality estimate directly from a Givens circuit

The sign is negative since S = -i G and R_ℓ contributes a second -i.
Here G = X_(π/2). The theorem concerns the finite sum in the paper. The
identification with a spectral Fourier coefficient is a separate step.
-/
namespace FourierLowerBound.Circuit
noncomputable section
open Real

def term (k : ℕ) (gs : List (GivensGate (PhysicalIndex k))) (ℓ : ℕ) (i : PhysicalIndex k) : ℝ :=
  ∑ p ∈ Finset.range (ℓ+1), ∑ j,
    Walk.oddWeight p * targetEntry k (π/2) j i * rowPower gs i p ℓ j

/-- Formula for the real part of the positive-frequency score coefficient. -/
def mode (k : ℕ) (gs : List (GivensGate (PhysicalIndex k))) (ℓ : ℕ) : ℝ :=
  -(∑ i, term k gs ℓ i) / (Fintype.card (PhysicalIndex k) : ℝ)

theorem target_touched (k : ℕ) (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ π/4)
    (gs : List (GivensGate (PhysicalIndex k))) (hcompute : ComputesTarget k α gs)
    (i : PhysicalIndex k) : i ∈ touchedCoordinates gs := by
  by_contra hi
  have he := hcompute (fun j => if j = i then 1 else 0) i
  rw [runCircuit_untouched gs i hi] at he
  simp [mul_ite, target_diagonal] at he
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith [pi_pos])
  have ht := Real.sin_sq_add_cos_sq α
  rw [← he] at ht
  nlinarith

theorem weight_le (p : ℕ) : |Walk.oddWeight p| ≤ r := by
  have hr := r_pos
  rw [Walk.oddWeight]
  split_ifs with h
  · have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hp' : (0 : ℝ) < p := by linarith
    have hs : 2 / π ≤ r := by
      rw [r, div_le_div_iff₀ pi_pos (by positivity)]
      have h2 : √2 ≤ 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith [pi_gt_three]
    have hle := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hp)
    rw [abs_of_nonneg (by have := pi_pos; positivity)]
    exact (mul_le_of_le_one_right (by have := pi_pos; positivity) (by simpa using hle)).trans hs
  · simpa using hr.le

theorem flat (k : ℕ) (j i : PhysicalIndex k) :
    |targetEntry k (π/2) j i| ≤ r^k := by
  apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg r_pos.le k)).mp
  rw [sq_abs, ← pow_mul, Nat.mul_comm k, pow_mul, r, div_pow, Real.sq_sqrt (by norm_num)]
  cases j <;> cases i <;> simp [targetEntry, walsh_sq]

theorem term_bound (k : ℕ) (gs : List (GivensGate (PhysicalIndex k)))
    (ht : ∀ i, i ∈ touchedCoordinates gs) (u : ℕ) (hu : u ≤ k) (i : PhysicalIndex k) :
    |term k gs (k-u) i| ≤ r^(u+1) := by
  have hr := r_pos
  let ℓ := k-u
  have he (p : ℕ) :
      |∑ j, Walk.oddWeight p * targetEntry k (π/2) j i * rowPower gs i p ℓ j| ≤
      (r * r^k) * mass (rowPower gs i p) ℓ := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [mass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (weight_le p) (flat k j i) (abs_nonneg _) hr.le) (abs_nonneg _)
  rw [term]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (s := Finset.range (ℓ+1)) (fun p _ => he p))
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (mass_bound gs ht i ℓ (ℓ+1)) (by positivity))
  have hk : r^k = r^u * r^ℓ := by rw [← pow_add, Nat.add_sub_of_le hu]
  rw [hk, pow_succ]
  have ht' : r^ℓ * (√2)^ℓ = 1 := by
    rw [← mul_pow, r, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  exact le_of_eq (by linear_combination r * r^u * ht')

/-- The finite mode bound of Section 5, with no hypotheses on a walk. -/
theorem mode_bound (k : ℕ) (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ π/4)
    (gates : List (GivensGate (PhysicalIndex k))) (hcompute : ComputesTarget k α gates)
    (u : ℕ) (hu : u ≤ k) :
    |mode k gates (k-u)| ≤ (1 / Real.sqrt 2)^(u+1) := by
  have ht := target_touched k α hα hα₁ gates hcompute
  rw [mode, abs_div, abs_neg, Nat.abs_cast]
  have hn : 0 < (Fintype.card (PhysicalIndex k) : ℝ) := by
    simp [PhysicalIndex, WalshIndex]
  apply (div_le_iff₀ hn).mpr
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [mul_comm]
  simpa only [Finset.card_univ, nsmul_eq_mul, r] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => |term k gates (k-u) i|) (r^(u+1))
      (fun i _ => term_bound k gates ht u hu i)

end
end FourierLowerBound.Circuit
