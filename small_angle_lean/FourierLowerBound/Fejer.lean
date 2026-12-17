module

public import FourierLowerBound.CircuitMode
public import FourierLowerBound.Pairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! The two Fourier indices of §5. At fixed path length ℓ, only finitely many
powers occur. Multiplication by a Fejér weight is on p, not on ℓ. -/
namespace FourierLowerBound.V2
open Real MeasureTheory Set Filter Topology

theorem integral_cos_product (l j : ℕ) (hl : 0 < l) :
    ∫ t, cos ((j:ℝ)*t) * cos ((l:ℝ)*t) ∂arc = if j = l then π else 0 := by
  let f (a : ℕ) (t : ℝ) := cos ((a:ℝ)*t)
  have hf (a : ℕ) : Integrable (f a) arc :=
    (show Continuous (f a) by unfold f; fun_prop).integrableOn_Icc
  have he (t : ℝ) : cos ((j:ℝ)*t) * cos ((l:ℝ)*t) =
      (f (j-l+(l-j)) t + f (j+l) t) / 2 := by
    have hd : f (j-l+(l-j)) t = cos (j*t-l*t) := by
      unfold f
      rcases le_total j l with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, sub_mul,
          ← neg_sub, cos_neg]
      · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, sub_mul]
    rw [hd, show f (j+l) t = cos (j*t+l*t) by unfold f; rw [Nat.cast_add, add_mul]]
    linarith only [two_mul_cos_mul_cos (j*t) (l*t)]
  simp_rw [he]
  rw [integral_div, integral_add (hf _) (hf _)]
  unfold f
  rw [integral_cos_nat, integral_cos_nat, ite_eq_right (by omega : j+l ≠ 0)]
  split_ifs <;> first | omega | ring

noncomputable def fejerWeight (p N : ℕ) : ℝ := max 0 (1 - (p:ℝ)/((N:ℝ)+1))

theorem weight_limit (p : ℕ) :
    Tendsto (fejerWeight p) atTop (𝓝 1) := by
  have hm : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (p:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  unfold fejerWeight
  simpa only [sub_zero, max_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub hp)

variable (k : ℕ) (gs : List (GivensGate (PhysicalIndex k)))

noncomputable def fejerMode (l N : ℕ) : ℝ :=
  -(∑ i : PhysicalIndex k, ∑ p ∈ Finset.range (l+1), ∑ j : PhysicalIndex k,
    fejerWeight p N * (Walk.oddWeight p * targetEntry k (π/2) j i *
        Circuit.rowPower gs i p l j)) / (Fintype.card (PhysicalIndex k) : ℝ)

theorem fejerMode_limit (l : ℕ) :
    Tendsto (fejerMode k gs l) atTop (𝓝 (Circuit.mode k gs l)) := by
  unfold fejerMode Circuit.mode Circuit.term
  apply Tendsto.div_const
  apply Tendsto.neg
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro p _
  apply tendsto_finsetSum
  intro j _
  simpa only [one_mul] using (weight_limit p).mul_const
    (Walk.oddWeight p * targetEntry k (π/2) j i * Circuit.rowPower gs i p l j)

/-- The real finite polynomial after grouping terms by path length. -/
noncomputable def sigma (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ l ∈ Finset.Ico 1 (gs.length*N + 1), fejerMode k gs l N * cos ((l:ℝ)*t)

theorem sigma_continuous (N : ℕ) : Continuous (sigma k gs N) := by
  unfold sigma
  fun_prop

theorem sigma_coefficient (N j : ℕ) (hj : j ≤ gs.length*N) :
    cosineMoment (sigma k gs N) j = fejerMode k gs j N := by
  let s := Finset.Ico 1 (gs.length*N+1)
  let f (l : ℕ) (t : ℝ) := fejerMode k gs l N * (cos ((j:ℝ)*t) * cos ((l:ℝ)*t))
  have hf (l : ℕ) (_ : l ∈ s) : Integrable (f l) arc :=
    (show Continuous (f l) by unfold f; fun_prop).integrableOn_Icc
  have he (t : ℝ) : cos ((j:ℝ)*t) * sigma k gs N t = 2 * ∑ l ∈ s, f l t := by
    rw [sigma, mul_left_comm, Finset.mul_sum (s := s) (a := cos ((j:ℝ)*t))]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  unfold cosineMoment
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum s hf]
  have hterm (l : ℕ) (hl : l ∈ s) : (∫ t, f l t ∂arc) =
      fejerMode k gs l N * (if j = l then π else 0) := by
    unfold f
    rw [integral_const_mul, integral_cos_product _ _ (Finset.mem_Ico.mp hl).1]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj0 : j = 0
  · subst j
    rw [Finset.sum_eq_zero, mul_zero, zero_div]
    · simp [fejerMode, Walk.oddWeight]
    · intro l hl
      have h := (Finset.mem_Ico.mp hl).1
      rw [ite_eq_right (by omega), mul_zero]
  · have hm : j ∈ s := Finset.mem_Ico.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem j hm, ite_eq_left rfl]
    · have hp := pi_pos
      field_simp
    · intro l _ hne
      rw [ite_eq_right hne.symm, mul_zero]

/-- This hypothesis concerns the actual trigonometric polynomials built
from the gate list. The spectral sign expansion must still supply it. -/
structure FejerLimit (D : ℝ → ℝ) : Prop where
  bounded : ∀ N, ∀ t, |sigma k gs N t| ≤ 1
  limit : ∀ t, Tendsto (fun N => sigma k gs N t) atTop (𝓝 (D t))

variable {k gs} {D : ℝ → ℝ}

theorem FejerLimit.bound (h : FejerLimit k gs D) (t : ℝ) : |D t| ≤ 1 :=
  le_of_tendsto' (h.limit t).abs (fun N => h.bounded N t)

theorem FejerLimit.integrable (h : FejerLimit k gs D) : Integrable D arc := by
  have hm : AEStronglyMeasurable D arc :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (sigma_continuous k gs N).aestronglyMeasurable)
      (Eventually.of_forall h.limit)
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) arc := continuous_const.integrableOn_Icc
  exact hi.mono' hm (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact h.bound t)

theorem FejerLimit.coefficient (h : FejerLimit k gs D) (hm : 0 < gs.length)
    (j : ℕ) : cosineMoment D j = Circuit.mode k gs j := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) arc := continuous_const.integrableOn_Icc
  have hlim : Tendsto (fun N => cosineMoment (sigma k gs N) j) atTop (𝓝 (cosineMoment D j)) := by
    unfold cosineMoment
    apply Tendsto.div_const
    apply tendsto_integral_of_dominated_convergence _ _ hi
    · intro N
      exact Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (h.bounded N t))
    · exact Eventually.of_forall (fun t => tendsto_const_nhds.mul (h.limit t))
    · intro N
      exact ((show Continuous (fun t : ℝ => cos ((j:ℝ)*t)) by fun_prop).mul
        (sigma_continuous k gs N)).aestronglyMeasurable
  apply tendsto_nhds_unique_of_eventuallyEq hlim (fejerMode_limit k gs j)
  filter_upwards [eventually_ge_atTop j] with N hN
  exact sigma_coefficient k gs N j (hN.trans (Nat.le_mul_of_pos_left N hm))

theorem FejerLimit.mean (h : FejerLimit k gs D) (hm : 0 < gs.length) :
    ∫ t, D t ∂arc = 0 := by
  have hz := h.coefficient hm 0
  simp only [cosineMoment, Nat.cast_zero, zero_mul, cos_zero, one_mul] at hz
  have he : Circuit.mode k gs 0 = 0 := by
    simp [Circuit.mode, Circuit.term, Walk.oddWeight]
  rw [he, div_eq_iff (show 2*π ≠ 0 by positivity), zero_mul] at hz
  exact hz

end FourierLowerBound.V2
