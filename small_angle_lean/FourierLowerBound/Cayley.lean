module

public import FourierLowerBound.Scalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
The scalar part of Sections 7.2 and 7.3. For a fixed vector, each weight
is a quadratic form of a fixed positive matrix. Zero weights are explicitly
allowed to suppress poles inside the interval. The speed comparison uses
the variance and the mean value theorem, with no eigenvector derivatives.
-/
namespace FourierLowerBound.V2
open Real
variable {ι : Type*} [Fintype ι]

noncomputable def cayleyTerm (ψ t : ℝ) : ℝ :=
  -cos ((t+ψ)/2) / sin ((t+ψ)/2)

noncomputable def cayleyMean (a ψ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * cayleyTerm (ψ i) t

noncomputable def cayleySpeed (a ψ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * ((1 + cayleyTerm (ψ i) t ^ 2) / 2)

theorem cayleyTerm_deriv (ψ t : ℝ) (hp : sin ((t+ψ)/2) ≠ 0) :
    HasDerivAt (cayleyTerm ψ) ((1 + cayleyTerm ψ t ^ 2) / 2) t := by
  have hx : HasDerivAt (fun y : ℝ => (y+ψ)/2) (1/2) t :=
    ((hasDerivAt_id' t).add_const ψ).div_const 2
  have hd := hx.cos.neg.div hx.sin hp
  have identity (x : ℝ) (h : sin x ≠ 0) :
      (-(-sin x * (1/2)) * sin x - (-cos x) * (cos x * (1/2))) / sin x ^ 2 =
        (1 + (-cos x / sin x)^2)/2 := by
    field_simp
    ring
  rw [cayleyTerm, ← identity _ hp]
  exact hd

theorem cayleyMean_deriv (a ψ : ι → ℝ) (t : ℝ)
    (hp : ∀ i, a i ≠ 0 → sin ((t+ψ i)/2) ≠ 0) :
    HasDerivAt (cayleyMean a ψ) (cayleySpeed a ψ t) t := by
  apply HasDerivAt.fun_sum (A := fun i x => a i * cayleyTerm (ψ i) x)
  intro i _
  by_cases h : a i = 0
  · simpa only [h, zero_mul] using (hasDerivAt_const t (0 : ℝ))
  · exact (cayleyTerm_deriv (ψ i) t (hp i h)).const_mul (a i)

/-- A convenient form of the elementary weighted variance inequality. -/
theorem cayley_variance (a ψ : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (t : ℝ) : 1 + cayleyMean a ψ t ^ 2 ≤ 2 * cayleySpeed a ψ t := by
  let y := cayleyMean a ψ t
  have h (i : ι) :
      a i * (1 - y^2) + (a i * cayleyTerm (ψ i) t) * (2 * y) ≤
        2 * (a i * ((1 + cayleyTerm (ψ i) t ^ 2)/2)) := by
    linarith only [mul_nonneg (ha i) (sq_nonneg (cayleyTerm (ψ i) t - y))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ha1,
      ← Finset.mul_sum] at hs
  change 1 * (1 - y^2) + y * (2*y) ≤ 2 * cayleySpeed a ψ t at hs
  change 1 + y^2 ≤ _
  linarith only [hs]

private theorem advance_of_deriv (f f' : ℝ → ℝ) {u v b : ℝ} (huv : u ≤ v)
    (hd : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x)
    (hlo : ∀ x ∈ Set.Icc u v, b ≤ f' x) : f u + b * (v-u) ≤ f v := by
  rcases huv.eq_or_lt with e | h
  · simp [e]
  have hc : ContinuousOn f (Set.Icc u v) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' h hc
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hl := hlo t (Set.Ioo_subset_Icc_self ht)
  rw [he, le_div_iff₀ (sub_pos.mpr h)] at hl
  linarith

theorem cayley_mono (a ψ : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {u v : ℝ} (huv : u ≤ v)
    (hp : ∀ t ∈ Set.Icc u v, ∀ i, a i ≠ 0 → sin ((t+ψ i)/2) ≠ 0) :
    cayleyMean a ψ u ≤ cayleyMean a ψ v := by
  have h := advance_of_deriv (cayleyMean a ψ) (cayleySpeed a ψ) (b := 0) huv
    (fun t ht => cayleyMean_deriv a ψ t (hp t ht))
    (fun _ _ => Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (by positivity)))
  simpa using h

theorem cayley_advance (a ψ : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    {u v : ℝ} (huv : u ≤ v)
    (hp : ∀ t ∈ Set.Icc u v, ∀ i, a i ≠ 0 → sin ((t+ψ i)/2) ≠ 0) :
    2 * arctan (cayleyMean a ψ u) + (v-u) ≤ 2 * arctan (cayleyMean a ψ v) := by
  let f := fun t => 2 * arctan (cayleyMean a ψ t)
  let f' := fun t => 2 * (1 / (1 + cayleyMean a ψ t ^ 2) * cayleySpeed a ψ t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc u v) : HasDerivAt f (f' t) t :=
    (cayleyMean_deriv a ψ t (hp t ht)).arctan.const_mul 2
  have hlo (t : ℝ) (_ : t ∈ Set.Icc u v) : 1 ≤ f' t := by
    have h : 0 < 1 + cayleyMean a ψ t ^ 2 := by positivity
    unfold f'
    field_simp
    linarith only [cayley_variance a ψ ha ha1 t]
  simpa only [f, one_mul] using advance_of_deriv f f' huv hd hlo

end FourierLowerBound.V2
