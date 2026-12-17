module

public import FourierLowerBound.Scalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
Section 8.1. The real part of the paired Fourier coefficient at frequency
k-u is denoted d u. We work directly with finite sums. The geometric tail
is estimated by an exact rational telescoping identity.
-/
namespace FourierLowerBound.V2
open Real

/-- The coefficient of the sine kernel at frequency k-u, including a zero
summand at j = 0. -/
noncomputable def kernelCoeff (k u : ℕ) : ℝ :=
  (2 / (k : ℝ)) * ∑ j ∈ Finset.range u,
     sin (π * (j : ℝ) / k) * sin (π * ((u : ℝ) - j) / k)

private theorem overlap_sum (u : ℕ) :
    ∑ j ∈ Finset.range u, (j : ℝ) * ((u : ℝ) - j) = ((u : ℝ)^3 - u)/6 := by
  let F := fun j : ℕ => (u : ℝ) * j * ((j : ℝ) - 1) / 2 -
    (j : ℝ) * ((j : ℝ) - 1) * (2 * (j : ℝ) - 1) / 6
  have step (j : ℕ) : (j : ℝ) * ((u : ℝ) - j) = F (j+1) - F j := by
    simp only [F, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [step]
  rw [Finset.sum_range_sub]
  simp only [F, Nat.cast_zero]
  ring

theorem kernelCoeff_le (k u : ℕ) :
    |kernelCoeff k u| ≤ π^2 * ((u : ℝ)^3 - u) / (3 * (k : ℝ)^3) := by
  rw [kernelCoeff, abs_mul, abs_of_nonneg (show 0 ≤ 2 / (k : ℝ) by positivity)]
  calc
    _ ≤ 2 / (k : ℝ) * ∑ j ∈ Finset.range u,
        ((π^2 / (k : ℝ)^2) * ((j : ℝ) * ((u : ℝ) - j))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      have hju : (j : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hd := sub_nonneg.mpr hju
      rw [abs_mul]
      calc
        _ ≤ |π * (j : ℝ) / k| * |π * ((u : ℝ) - j) / k| :=
          mul_le_mul abs_sin_le_abs abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
        _ = _ := by
          rw [abs_of_nonneg (show 0 ≤ π * (j : ℝ) / k by positivity),
              abs_of_nonneg (show 0 ≤ π * ((u : ℝ) - j) / k by positivity)]
          ring
    _ = _ := by
      rw [← Finset.mul_sum, overlap_sum]
      ring

/-- The rational coefficients solve P(u) - 0.71 P(u+1) = u³ - u. -/
private noncomputable def tailBound (u : ℕ) : ℝ :=
  (71/100 : ℝ)^u * ((100/29 : ℝ) * u^3 + (21300/841 : ℝ) * u^2 +
    (3558200/24389 : ℝ) * u + (302460000/707281 : ℝ))

private theorem tail_step (u : ℕ) :
    ((u : ℝ)^3 - u) * (71/100 : ℝ)^u = tailBound u - tailBound (u+1) := by
  simp only [tailBound, pow_succ (71/100 : ℝ), Nat.cast_add, Nat.cast_one]
  ring

private theorem cubic_nonneg (u : ℕ) : 0 ≤ (u : ℝ)^3 - u := by
  cases u with
  | zero => norm_num
  | succ v =>
    rw [Nat.cast_succ]
    ring_nf
    positivity

private theorem geometric_bound (k : ℕ) :
    (∑ u ∈ Finset.Ico 2 k, ((u : ℝ)^3 - u) * (71/100 : ℝ)^u) ≤
      302460000/707281 := by
  calc
    _ ≤ ∑ u ∈ Finset.range k, ((u : ℝ)^3 - u) * (71/100 : ℝ)^u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2
      · intro u _ _
        exact mul_nonneg (cubic_nonneg u) (by positivity)
    _ = tailBound 0 - tailBound k := by
      simp_rw [tail_step]
      exact Finset.sum_range_sub' tailBound k
    _ ≤ _ := by
      have hn : 0 ≤ tailBound k := by unfold tailBound; positivity
      have hz : tailBound 0 = 302460000/707281 := by norm_num [tailBound]
      linarith

/-- Given the locality bound on the positive modes, pairing positive and
negative frequencies against the kernel costs strictly less than 2000/k³. -/
theorem kernel_upper (k : ℕ) (hk : 0 < k) (d : ℕ → ℝ)
    (hd : ∀ u ∈ Finset.Ico 2 k, |d u| ≤ (1 / Real.sqrt 2) ^ (u+1)) :
    |2 * ∑ u ∈ Finset.Ico 2 k, kernelCoeff k u * d u| < 2000 / (k : ℝ)^3 := by
  have hx : 1 / Real.sqrt 2 ≤ (71/100 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hp : π ≤ (22/7 : ℝ) := by linarith [pi_lt_d20]
  let a : ℝ := (22/7 : ℝ)^2 / (3 * (k : ℝ)^3) * (71/100)
  have ha : 0 ≤ a := by unfold a; positivity
  have bound (u : ℕ) (hu : u ∈ Finset.Ico 2 k) :
      |kernelCoeff k u * d u| ≤ a * (((u : ℝ)^3 - u) * (71/100 : ℝ)^u) := by
    have hnn := cubic_nonneg u
    rw [abs_mul]
    calc
      _ ≤ (π^2 * ((u : ℝ)^3 - u) / (3 * (k : ℝ)^3)) *
          (1 / Real.sqrt 2) ^ (u+1) :=
        mul_le_mul (kernelCoeff_le k u) (hd u hu) (abs_nonneg _) (by positivity)
      _ ≤ ((22/7 : ℝ)^2 * ((u : ℝ)^3 - u) / (3 * (k : ℝ)^3)) *
          (71/100 : ℝ) ^ (u+1) := by gcongr
      _ = _ := by unfold a; rw [pow_succ]; ring
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ 2 * ∑ u ∈ Finset.Ico 2 k, a * (((u : ℝ)^3 - u) * (71/100 : ℝ)^u) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum bound)) (by norm_num)
    _ ≤ 2 * (a * (302460000/707281)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (geometric_bound k) ha) (by norm_num)
    _ < _ := by
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      unfold a
      field_simp
      norm_num

end FourierLowerBound.V2
