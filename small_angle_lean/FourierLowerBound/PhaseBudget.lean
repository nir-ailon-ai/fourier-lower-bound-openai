module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The determinant argument in Section 7.3 for a single segment.
Use the limits of the argument sum from within this segment at its ends.
The two limits at a cut need not agree, but their exponentials do.
-/
namespace FourierLowerBound.V2
open Real

/-- The determinant identity along a continuous lift of the *sum* of angles.
The parameters u and v are the actual endpoints of the segment. -/
def PhaseBudget (q duration advance : ℝ) : Prop :=
  ∃ (u v : ℝ) (F : ℝ → ℝ), u ≤ v ∧ v - u = duration ∧ F v - F u = advance ∧
    ContinuousOn F (Set.Icc u v) ∧
    ∀ t ∈ Set.Icc u v,
      Complex.exp ((F t : ℂ) * Complex.I) = Complex.exp (((q*t : ℝ) : ℂ) * Complex.I)

/-- The difference of two continuous lifts cannot change by a period.
Otherwise the intermediate value property would force a positive difference
at most π in absolute value with cosine one. -/
theorem phase_budget {q d a : ℝ} (h : PhaseBudget q d a) : a = q*d := by
  obtain ⟨u, v, F, huv, rfl, rfl, hc, hdet⟩ := h
  let G := fun t => F t - q * t
  have he (t : ℝ) (ht : t ∈ Set.Icc u v) :
      Complex.exp ((G t : ℂ) * Complex.I) = 1 := by
    unfold G
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hdet _ ht, div_self (Complex.exp_ne_zero _)]
  have hg : ContinuousOn G (Set.Icc u v) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  have hcos (t : ℝ) (ht : t ∈ Set.Icc u v) : cos |G t - G u| = 1 := by
    rw [cos_abs, ← Complex.exp_ofReal_mul_I_re, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        he _ ht, he _ (Set.left_mem_Icc.mpr huv), div_one, Complex.one_re]
  have heq : G v = G u := by
    by_contra hn
    have hd : 0 < |G v - G u| := abs_pos.mpr (sub_ne_zero.mpr hn)
    let x := min π |G v - G u|
    have hx : 0 < x := lt_min pi_pos hd
    have hx' : x ≤ π := min_le_left _ _
    have hc' : ContinuousOn (fun t => |G t - G u|) (Set.Icc u v) :=
      (hg.sub continuousOn_const).abs
    have hmem : x ∈ Set.Icc |G u - G u| |G v - G u| := by
      refine ⟨?_, min_le_right _ _⟩
      simpa only [sub_self, abs_zero] using hx.le
    obtain ⟨t, ht, he'⟩ := intermediate_value_Icc huv hc' hmem
    have hv := hcos t ht
    change |G t - G u| = x at he'
    rw [he'] at hv
    have hzero := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos] : -(2*π) < x)
      (by linarith [pi_pos] : x < 2*π)).mp hv
    exact hx.ne' hzero
  unfold G at heq
  linarith only [heq]

end FourierLowerBound.V2
