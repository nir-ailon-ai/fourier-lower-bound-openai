module

public import FourierLowerBound.Entropy
public import FourierLowerBound.TouchCount
public import FourierLowerBound.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! The physical circuit statement of Theorem 1.1. The two elementary lower
bounds give the full claimed constant on several ranges without spectral input. -/
namespace FourierLowerBound.V2
open Real

noncomputable def width (k : ℕ) : ℝ := 2 * (2:ℝ)^k
noncomputable def visits (k m : ℕ) : ℝ := 2 * (m:ℝ) / width k

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem width_log (k : ℕ) : logb 2 (width k) = (k:ℝ)+1 := by
  have h : logb 2 2 = 1 := by
    rw [logb, div_self (log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  rw [width, mul_comm, ← pow_succ, logb_pow, h, mul_one, Nat.cast_succ]

/-- The manuscript theorem as a proposition for a fixed width and angle. -/
def LowerBound (k : ℕ) (α : ℝ) : Prop :=
  ∀ gates : List (GivensGate (PhysicalIndex k)), ComputesTarget k α gates →
    width k / 12 * √(sin α) * logb 2 (width k) ≤ (gates.length : ℝ)

theorem visits_iff (k m : ℕ) (α : ℝ) :
    width k / 12 * √(sin α) * logb 2 (width k) ≤ (m:ℝ) ↔
      ((k:ℝ)+1) * √(sin α)/6 ≤ visits k m := by
  rw [width_log, visits, le_div_iff₀ (width_pos k)]
  constructor <;> intro h <;> linarith only [h]

theorem baseline (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gates : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gates) :
    1 ≤ visits k gates.length ∧ (k:ℝ) * sin α ≤ visits k gates.length := by
  have hr : (2:ℝ) * 2^k ≤ 2 * (gates.length : ℝ) := by
    exact_mod_cast physical_linear_lower_bound k α ha ha' gates hc
  have he := physical_entropy_lower_bound k α ha ha' gates hc
  unfold visits
  rw [le_div_iff₀ (width_pos k), le_div_iff₀ (width_pos k)]
  unfold width
  constructor <;> linarith only [hr, he]

theorem necessary_range (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gates : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gates)
    (hf : (gates.length:ℝ) < width k / 12 * √(sin α) * logb 2 (width k)) :
    Difficult k (visits k gates.length) α := by
  obtain ⟨hr, he⟩ := baseline k α ha ha' gates hc
  have hd : (k:ℝ) ≤ 33 ∨ 34 ≤ (k:ℝ) := by
    exact_mod_cast (show k ≤ 33 ∨ 34 ≤ k by omega)
  exact difficult_of_failure (by positivity) hd ha ha' hr he
    (lt_of_not_ge (mt (visits_iff k gates.length α).mpr (not_le_of_gt hf)))

/-- Unconditional cases of the exact 1/12 statement, including every angle
for n ≤ 2^34. The second and third numerical tests are complementary ways
that the rank and shifted-entropy estimates can dominate the desired bound. -/
theorem main_easy_ranges (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (heasy : k ≤ 33 ∨ 3/100 ≤ α ∨
      ((k:ℝ)+1) * √(sin α) ≤ 6 ∨ (k:ℝ)+1 ≤ 6*(k:ℝ)*√(sin α)) :
    LowerBound k α := by
  intro gates hc
  by_contra! hf
  obtain ⟨hk, hα, _, _⟩ := necessary_range k α ha ha' gates hc hf
  obtain ⟨hr, he⟩ := baseline k α ha ha' gates hc
  have hv := lt_of_not_ge (mt (visits_iff k gates.length α).mpr (not_le_of_gt hf))
  rcases heasy with h | h | h | h
  · have h' : (k:ℝ) ≤ 33 := by exact_mod_cast h
    linarith
  · exact (not_lt.mpr h) hα
  · linarith
  · have hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
    have hm := mul_le_mul_of_nonneg_right h (sqrt_nonneg (sin α))
    rw [mul_assoc (6*(k:ℝ)), ← sq, sq_sqrt hs.le] at hm
    linarith only [he, hv, hm]

/-- An equivalent form of the unconditional small-width result, with the
gate model and conclusion exposed in the theorem type. -/
theorem physical_one_twelfth_small_width (k : ℕ) (hk : k ≤ 33) (α : ℝ)
    (ha : 0 < α) (ha' : α ≤ π/4)
    (gates : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gates) :
    (2 * (2:ℝ)^k) / 12 * √(sin α) * logb 2 (2 * (2:ℝ)^k) ≤ (gates.length:ℝ) :=
  main_easy_ranges k α ha ha' (Or.inl hk) gates hc

end FourierLowerBound.V2
