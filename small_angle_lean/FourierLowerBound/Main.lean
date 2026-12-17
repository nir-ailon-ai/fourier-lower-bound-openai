module

public import FourierLowerBound.FixedCompression
public import FourierLowerBound.Relative
public import FourierLowerBound.WordAngles
public import FourierLowerBound.BadCount

@[expose] public section

/-!
# Lower bound for the small Fourier component

This proves the circuit theorem with the full-width logarithm and constant
1/12. The step controlling negative values of the score uses the fixed-time
comparison in AlternateOuter.txt instead of following moving eigenvalues.
-/
namespace FourierLowerBound.V2
open Real Matrix Filter
noncomputable section

namespace Fixed

theorem outer_short (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gs : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gs)
    (F : SpectralFrame k gs) (t : ℝ) (ht : 0 < t) (ht' : t < π-α) :
    -(2*(visits k gs.length-1)/(π-α)*t + 2*visits k gs.length/(π-α)^2*t^2) ≤ F.score t := by
  let b := visits k gs.length
  let n := (Fintype.card (PhysicalIndex k) : ℝ)
  have hn : 0 < Fintype.card (PhysicalIndex k) := Fintype.card_pos
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  have hw : n = width k := by simp [n, PhysicalIndex, WalshIndex, width, two_mul]
  have hb : 1 ≤ b := (baseline k α ha ha' gs hc).1
  obtain ⟨B,γ,hu,hγ,hcost,he⟩ := word_angles gs (Circuit.target_touched k α ha ha' gs hc)
    t ht (by linarith [pi_pos])
  let bad := Finset.univ.filter (fun i => π-α-t ≤ γ i)
  have hsum : (∑ i, γ i) ≤ n * (b-1) * t := by
    change _ ≤ (2 * (gs.length : ℝ) - n) * t at hcost
    have e : n * (b-1) = 2 * (gs.length : ℝ) - n := by
      simp only [b, visits, hw, mul_sub, mul_one, mul_div_cancel₀ _ (width_pos k).ne']
    rw [e]
    exact hcost
  have hbad : (bad.card:ℝ) / n ≤ (b-1)*t/(π-α) + b*t^2/(π-α)^2 :=
    bad_count γ (fun i => (hγ i).1) b t (π-α) hb ht ht' hn hsum
  have hneg (v : PhysicalIndex k → ℂ) (hv : v ≠ 0)
      (hm : (star v ⬝ᵥ phasedWord t gs *ᵥ v).im ≤ 0)
      (hg : ∀ i ∈ bad, (Bᴴ *ᵥ v) i = 0) :
      (star (v + phasedWord t gs *ᵥ v) ⬝ᵥ
        targetSign k *ᵥ (v + phasedWord t gs *ᵥ v)).re < 0 := by
    apply relative_negative k α ha ha' gs hc t v hm
    exact positive_form _ B γ hu (fun i => (hγ i).1) t ht he ha ha' v hv
      (fun i hi => hg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  have hs : (targetSign k)ᴴ * targetSign k = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (targetSign_unitary k)
  have htrace := lower_trace (phasedWord t gs) (targetSign k) (F.U t) B (F.θ t)
    (F.hu t) hs (F.he t) bad hneg
  have hscore : -2*(bad.card : ℝ) / n ≤ F.score t :=
    div_le_div_of_nonneg_right
      (signed_sum _ (F.θ t) (trace_zero k (F.U t) (F.hu t)) _ htrace) hn'.le
  apply le_trans _ hscore
  change -(2*(b-1)/(π-α)*t + 2*b/(π-α)^2*t^2) ≤ _
  calc
    _ = -2 * ((b-1)*t/(π-α) + b*t^2/(π-α)^2) := by ring
    _ ≤ -2 * ((bad.card:ℝ) / n) := mul_le_mul_of_nonpos_left hbad (by norm_num)
    _ = _ := by ring

/-- Evenness follows from the finite cosine polynomials. It does not
depend on coherence of the choices of eigenbases at t and −t. -/
theorem even_score {k : ℕ} {gs : List (GivensGate (PhysicalIndex k))} {D : ℝ → ℝ}
    (lim : FejerLimit k gs D) (t : ℝ) : D |t| = D t := by
  apply tendsto_nhds_unique_of_eventuallyEq (lim.limit |t|) (lim.limit t)
  apply Eventually.of_forall
  intro N
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · simp only [abs_of_nonpos ht, sigma, mul_neg, cos_neg]

theorem outer_all (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gs : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gs)
    (F : SpectralFrame k gs) (t : ℝ) :
    -(2*(visits k gs.length-1)/(π-α)*|t| + 2*visits k gs.length/(π-α)^2*t^2)
      ≤ F.score t := by
  have lim : FejerLimit k gs F.score := Circuit.spectral_limit k gs
    (Circuit.target_touched k α ha ha' gs hc) F.U F.θ F.hu F.he F.hθ
  have hb := (baseline k α ha ha' gs hc).1
  have hr : 0 < π-α := by linarith [pi_pos]
  by_cases hz : t = 0
  · subst t
    have hcore := core_of_eigenbasis k α gs F.score (Circuit.a k F.U) F.θ F.U
      F.hu F.he (by intros; rfl) (by intros; rfl)
    have h := core_estimate ha ha' hc hcore 0
    simp only [abs_zero, mul_zero, zero_div, sub_zero] at h
    simpa using (zero_le_one.trans h)
  by_cases ht : |t| < π-α
  · have h := outer_short k α ha ha' gs hc F |t| (abs_pos.mpr hz) ht
    rwa [sq_abs, even_score lim t] at h
  have h1 := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sub_nonneg.mpr hb)) hr.le) (abs_nonneg t)
  have h2 : 1 ≤ 2 * visits k gs.length/(π-α)^2*t^2 := by
    have hs : (π-α)^2 ≤ t^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le (le_of_not_gt ht) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hs.trans (le_mul_of_one_le_left (sq_nonneg t) (by linarith))
  linarith only [h1, h2, (abs_le.mp (lim.bound t)).1]

end Fixed

theorem full_lower_bound (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4) :
    LowerBound k α := by
  apply one_twelfth_of_outer k α ha ha'
  intro gs hc _
  obtain ⟨F⟩ := frame_exists k gs
  exact ⟨F, Eventually.of_forall (Fixed.outer_all k α ha ha' gs hc F)⟩

/-- The main theorem. Here 2 * 2^k is the full number of live real
coordinates. All gate angles are arbitrary reals. -/
theorem physical_one_twelfth (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ π/4)
    (gates : List (GivensGate (PhysicalIndex k))) (hc : ComputesTarget k α gates) :
    (2 * (2:ℝ)^k) / 12 * √(sin α) * logb 2 (2 * (2:ℝ)^k) ≤ (gates.length:ℝ) :=
  full_lower_bound k α ha ha' gates hc

end
end FourierLowerBound.V2
