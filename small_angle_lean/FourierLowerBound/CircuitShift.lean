module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
# Positive angle cost of an affine determinant update

This is the scalar part of §1 of AlternateOuter.txt. The two spectra are
fixed. A path inside the unit disk keeps track of the choice of argument.
-/
namespace FourierLowerBound.V2
noncomputable section
open Real Filter Topology
open scoped ComplexConjugate

private def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

private theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl

private theorem cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  apply Complex.ext <;> simp only [cis, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]

private theorem cis_conj (x : ℝ) : cis x * conj (cis x) = 1 := by
  rw [← cis_neg, ← cis_add, add_neg_cancel]
  simp [cis]

private theorem affine_im (a b : ℂ) (t : ℝ) :
    (cis (-(t/2)) * (a + b * cis t) * conj (a+b)).im =
      (‖b‖^2 - ‖a‖^2) * sin (t / 2) := by
  have he : cis (-(t/2)) * cis t = cis (t/2) := by
    rw [← cis_add, show -(t/2)+t=t/2 by ring]
  have hexp : cis (-(t/2)) * (a + b * cis t) =
      conj (cis (t/2)) * a + cis (t/2) * b := by
    rw [mul_add, mul_comm b, ← mul_assoc, he, cis_neg]
  rw [hexp, map_add]
  generalize hx : cis (t/2) = u
  have hi : u.im = sin (t/2) := by rw [← hx, cis, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.conj_im,
    Complex.conj_re, Complex.sq_norm, Complex.normSq_apply, hi]
  ring

variable {ι : Type*} [Fintype ι]

private def phaseSum (γ : ι → ℝ) (z : ℂ) : ℝ :=
  ∑ i, Complex.arg (1 - z * cis (γ i))

private theorem polar_prod (γ : ι → ℝ) (z : ℂ) :
    ∏ i, (1 - z * cis (γ i)) =
      ((∏ i, ‖1 - z * cis (γ i)‖ : ℝ) : ℂ) * cis (phaseSum γ z) := by
  rw [phaseSum, cis, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Complex.norm_mul_exp_arg_mul_I _).symm

private theorem not_equal (γ γ' : ι → ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 2*π)
    (z a b : ℂ) (hab : ‖b‖ < ‖a‖)
    (h : (∏ i, (1 - z * cis (γ i))) = a+b)
    (h' : (∏ i, (1 - z * cis (γ' i))) = a+b*cis t) :
    phaseSum γ' z - phaseSum γ z ≠ t/2 := by
  intro he
  have hneg : (cis (-(t/2)) * (a + b * cis t) * conj (a+b)).im < 0 := by
    rw [affine_im]
    exact mul_neg_of_neg_of_pos
      (sub_neg.mpr (pow_lt_pow_left₀ hab (norm_nonneg _) (by decide)))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [← h', ← h, polar_prod γ' z, polar_prod γ z, map_mul, Complex.conj_ofReal,
    mul_left_comm (cis _), ← cis_add, show -(t/2)+phaseSum γ' z = phaseSum γ z by linarith,
    mul_mul_mul_comm, cis_conj, mul_one, ← Complex.ofReal_mul, Complex.ofReal_im] at hneg
  exact (lt_irrefl 0) hneg

private def path (x : ℝ) : ℂ := (1 + cis x)/2

private theorem cos_strict (x : ℝ) (hx : 0 < x) (hu : x < 2*π) : cos x < 1 := by
  refine (cos_le_one _).lt_of_ne ?_
  exact fun h => hx.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) hu).mp h)

private theorem path_lt (x : ℝ) (hx : 0 < x) (hu : x ≤ π) : ‖path x‖ < 1 := by
  rw [path, norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num)]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, cis,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq x, cos_strict x hx (by linarith)]

private theorem path_pi : path π = 0 := by
  simp [path, cis, Complex.exp_pi_mul_I]

private theorem in_slit (x : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    1 - z * cis x ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine (Complex.re_le_norm _).trans_lt ?_
  simpa only [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one] using hz

private theorem phase_cont (γ : ι → ℝ) (δ : ℝ) (hd : 0 < δ) :
    ContinuousOn (fun x => phaseSum γ (path x)) (Set.Icc δ π) := by
  apply continuousOn_finsetSum
  intro i _ x hx
  have hc : Continuous (fun y => 1 - path y * cis (γ i)) := by
    unfold path cis
    fun_prop
  exact ContinuousAt.comp_continuousWithinAt (f := fun y => 1 - path y * cis (γ i)) (x := x)
    (Complex.continuousAt_arg (in_slit _ _ (path_lt x (hd.trans_le hx.1) hx.2))) hc.continuousWithinAt


private theorem boundary_arg (x : ℝ) (hx : 0 < x) (hu : x < 2*π) :
    Complex.arg (1 - cis x) = x/2 - π/2 := by
  have hfac : 1 - cis x = ((2 * sin (x/2) : ℝ) : ℂ) * cis (x/2-π/2) := by
    have hc := cos_two_mul (x/2)
    have hs := sin_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at hc hs
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, cis,
        Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] <;>
      nlinarith [sin_sq_add_cos_sq (x/2)]
  rw [hfac, Complex.arg_real_mul _ (mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))), cis, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self two_pi_pos).mpr ⟨by linarith, by linarith⟩

private theorem path_limit (x : ℝ) (hx : x ∈ Set.Ico 0 (2*π)) :
    Tendsto (fun δ => Complex.arg (1 - path δ * cis x)) (𝓝[>] 0) (𝓝 (x/2-π/2)) := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    have hc : Continuous (fun δ : ℝ => δ/2-π/2) := by fun_prop
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with δ hδ
    have he : 1 - path δ * cis 0 = ((1/2 : ℝ) : ℂ) * (1 - cis δ) := by
      rw [show cis 0 = 1 by simp [cis], path]
      push_cast
      ring
    rw [he, Complex.arg_real_mul _ (by norm_num), boundary_arg δ hδ.1 hδ.2]
  · have hz : path 0 = 1 := by simp [path, cis]
    have hc : Continuous (fun δ : ℝ => 1 - path δ * cis x) := by unfold path cis; fun_prop
    have hs : 1 - path 0 * cis x ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [hz, one_mul, Complex.sub_re, Complex.one_re, cis, Complex.exp_ofReal_mul_I_re]
      exact sub_pos.mpr (cos_strict x h hx.2)
    have ht := (ContinuousAt.comp (f := fun δ => 1 - path δ * cis x) (x := 0)
      (Complex.continuousAt_arg hs) hc.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Function.comp_def, hz, one_mul, boundary_arg x h hx.2] using ht

private theorem phase_limit (γ : ι → ℝ) (hγ : ∀ i, γ i ∈ Set.Ico 0 (2*π)) :
    Tendsto (fun δ => phaseSum γ (path δ)) (𝓝[>] 0)
      (𝓝 ((∑ i, γ i)/2 - (Fintype.card ι : ℝ) * (π/2))) := by
  simpa only [phaseSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_div] using
    (tendsto_finsetSum Finset.univ (fun i _ => path_limit (γ i) (hγ i)))

/-- The sum of positive lifts increases by at most t when a rank-one phase
is applied, stated in terms of the pre- and post-update determinant products. -/
theorem shift_sum (γ γ' : ι → ℝ) (hγ : ∀ i, γ i ∈ Set.Ico 0 (2*π))
    (hγ' : ∀ i, γ' i ∈ Set.Ico 0 (2*π)) (t : ℝ) (ht : 0<t) (ht' : t<2*π)
    (haff : ∀ z : ℂ, ‖z‖<1 → ∃ a b : ℂ, ‖b‖<‖a‖ ∧
      (∏ i, (1-z*Complex.exp ((γ i : ℂ)*Complex.I)))=a+b ∧
      (∏ i, (1-z*Complex.exp ((γ' i : ℂ)*Complex.I)))=a+b*Complex.exp ((t:ℂ)*Complex.I)) :
    (∑ i, γ' i) ≤ (∑ i, γ i) + t := by
  have hh (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 π) : phaseSum γ' (path δ) - phaseSum γ (path δ) ≤ t/2 := by
    by_contra! hn
    let F := fun x => phaseSum γ' (path x) - phaseSum γ (path x)
    have hπ : F π = 0 := by simp [F, path_pi, phaseSum]
    have hc : ContinuousOn F (Set.Icc δ π) :=
      (phase_cont γ' δ hδ.1).sub (phase_cont γ δ hδ.1)
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hδ.2.le hc
      (show t/2 ∈ Set.Icc (F π) (F δ) from ⟨by rw [hπ]; linarith, hn.le⟩)
    obtain ⟨a,b,hab,h,h'⟩ := haff (path x) (path_lt x (hδ.1.trans_le hx.1) hx.2)
    exact not_equal γ γ' t ht ht' (path x) a b hab h h' he
  have h := le_of_tendsto ((phase_limit γ' hγ').sub (phase_limit γ hγ))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT pi_pos) hh)
  linarith only [h]

end
end FourierLowerBound.V2
