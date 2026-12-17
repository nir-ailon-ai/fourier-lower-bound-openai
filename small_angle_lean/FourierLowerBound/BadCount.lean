module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-! Count relative eigenangles outside the interval of positive comparison. -/
namespace FourierLowerBound.V2.Fixed

/-- Bound the fraction of directions with excess phase at least ρ−t.
The two cases interpolate the trivial bound one and the first-moment bound. -/
theorem bad_count {ι : Type*} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ i, 0 ≤ γ i)
    (b t ρ : ℝ) (_hb : 1 ≤ b) (ht : 0 < t) (hr : t < ρ) (hn : 0 < Fintype.card ι)
    (hsum : (∑ i, γ i) ≤ (Fintype.card ι : ℝ) * (b-1) * t) :
    ((Finset.univ.filter (fun i => ρ - t ≤ γ i)).card : ℝ) / (Fintype.card ι : ℝ) ≤
      (b-1)*t/ρ + b*t^2/ρ^2 := by
  let B := Finset.univ.filter (fun i => ρ - t ≤ γ i)
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hρ : 0 < ρ := ht.trans hr
  have hd : 0 < ρ - t := sub_pos.mpr hr
  change (B.card : ℝ) / (Fintype.card ι : ℝ) ≤ _
  rcases le_total ρ (b*t) with h|h
  · apply le_trans (b := (1 : ℝ))
    · rw [div_le_iff₀ hn', one_mul]
      exact_mod_cast Finset.card_le_univ B
    · have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht.le hρ.le)
      field_simp
      linarith only [hp]
  · have hc : (B.card : ℝ) * (ρ-t) ≤ (Fintype.card ι : ℝ) * (b-1) * t := by
      calc
        _ = ∑ _i ∈ B, (ρ-t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, γ i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i, γ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          fun i _ _ => hγ i
        _ ≤ _ := hsum
    apply le_trans (b := (b-1)*t/(ρ-t))
    · rw [div_le_div_iff₀ hn' hd]
      linarith only [hc]
    · have hp := mul_nonneg ht.le (sub_nonneg.mpr h)
      field_simp
      linarith only [hp]

end FourierLowerBound.V2.Fixed
