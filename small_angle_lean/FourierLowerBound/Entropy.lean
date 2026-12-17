module

public import FourierLowerBound.TouchCount
public import FourierLowerBound.Walsh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Matrix entropy in natural logarithms. A two-coordinate gate redistributes a
fixed mass in each column. Orthogonality makes the total mass moved two.
-/
namespace FourierLowerBound.Entropy
open Real

noncomputable def h (x : ℝ) := -x * log x

@[simp] lemma h_zero : h 0 = 0 := by simp [h]

private lemma mass_lower (x t : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
    -x * log t ≤ h x := by
  rcases hx.eq_or_lt with e|hx
  · subst x; simp
  · exact mul_le_mul_of_nonpos_left (log_le_log hx hxt) (neg_nonpos.mpr hx.le)

private lemma tangent_upper (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    h x ≤ -x * log t + x * log 2 + (t / 2 - x) := by
  rcases hx.eq_or_lt with e|hx
  · subst x; simp; positivity
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < t / 2 / x by positivity)
    rw [Real.log_div (by positivity) hx.ne', Real.log_div ht.ne' (by norm_num)] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog hx.le
    rw [sub_mul (t / 2 / x), div_mul_cancel₀ _ hx.ne'] at hmul
    unfold h
    linarith

private lemma pair_bound {a b c d : ℝ} (he : c ^ 2 + d ^ 2 = a ^ 2 + b ^ 2) :
    h (c ^ 2) + h (d ^ 2) ≤ h (a ^ 2) + h (b ^ 2) + (a ^ 2 + b ^ 2) * log 2 := by
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with ht|ht
  · have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith
    have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg d]
    have hd : d ^ 2 = 0 := by nlinarith
    simp [ha, hb, hc, hd]
  · have h₁ := mass_lower (a ^ 2) (a ^ 2 + b ^ 2) (sq_nonneg _) (by nlinarith)
    have h₂ := mass_lower (b ^ 2) (a ^ 2 + b ^ 2) (sq_nonneg _) (by nlinarith)
    have h₃ := tangent_upper (c ^ 2) _ (sq_nonneg _) ht
    have h₄ := tangent_upper (d ^ 2) _ (sq_nonneg _) ht
    linarith [congrArg (fun x => x * log (a ^ 2 + b ^ 2)) he, congrArg (fun x => x * log 2) he]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def phi (M : ι → ι → ℝ) := ∑ i, ∑ j, h ((M i j) ^ 2)

noncomputable def act (g : GivensGate ι) (M : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => g.apply (fun r => M r j) i

noncomputable def innerRow (u v : ι → ℝ) : ℝ := ∑ j, u j * v j

def Orth (M : ι → ι → ℝ) : Prop :=
  ∀ i j, innerRow (M i) (M j) = if i = j then 1 else 0

noncomputable def mix (a b : ℝ) (u v : ι → ℝ) := fun j => a * u j + b * v j

omit [DecidableEq ι] in
private lemma inner_mix_left (a b : ℝ) (u v w : ι → ℝ) :
    innerRow (mix a b u v) w = a * innerRow u w + b * innerRow v w := by
  simp only [mix, innerRow, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq ι] in
private lemma inner_mix_right (a b : ℝ) (u v w : ι → ℝ) :
    innerRow w (mix a b u v) = a * innerRow w u + b * innerRow w v := by
  simp only [mix, innerRow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

omit [Fintype ι] in
private lemma act_first (g : GivensGate ι) (M : ι → ι → ℝ) :
    act g M g.first = mix (cos g.angle) (sin g.angle) (M g.first) (M g.second) := by
  funext j; simp [act, GivensGate.apply, mix]

omit [Fintype ι] in
private lemma act_second (g : GivensGate ι) (M : ι → ι → ℝ) :
    act g M g.second = mix (-sin g.angle) (cos g.angle) (M g.first) (M g.second) := by
  funext j; simp [act, GivensGate.apply, g.distinct.symm, mix]

omit [Fintype ι] in
private lemma act_other (g : GivensGate ι) (M : ι → ι → ℝ) (i : ι)
    (hf : i ≠ g.first) (hs : i ≠ g.second) : act g M i = M i := by
  funext j; simp [act, hf, hs]

lemma act_orth (g : GivensGate ι) (M : ι → ι → ℝ) (ho : Orth M) : Orth (act g M) := by
  intro i j
  unfold Orth at ho
  by_cases ifst : i = g.first
  · subst i; rw [act_first]
    by_cases jfst : j = g.first
    · subst j; rw [act_first]
      simp [inner_mix_left, inner_mix_right, ho, g.distinct, g.distinct.symm]
      nlinarith [sin_sq_add_cos_sq g.angle]
    by_cases jsnd : j = g.second
    · subst j; rw [act_second]
      simp [inner_mix_left, inner_mix_right, ho, g.distinct, g.distinct.symm]
      ring
    rw [act_other _ _ _ jfst jsnd]
    simp [inner_mix_left, ho, Ne.symm jfst, Ne.symm jsnd]
  by_cases isnd : i = g.second
  · subst i; rw [act_second]
    by_cases jfst : j = g.first
    · subst j; rw [act_first]
      simp [inner_mix_left, inner_mix_right, ho, g.distinct, g.distinct.symm]
      ring
    by_cases jsnd : j = g.second
    · subst j; rw [act_second]
      simp [inner_mix_left, inner_mix_right, ho, g.distinct, g.distinct.symm]
      nlinarith [sin_sq_add_cos_sq g.angle]
    rw [act_other _ _ _ jfst jsnd]
    simp [inner_mix_left, ho, Ne.symm jfst, Ne.symm jsnd]
  rw [act_other _ _ _ ifst isnd]
  by_cases jfst : j = g.first
  · subst j; rw [act_first]; simp [inner_mix_right, ho, ifst, isnd]
  by_cases jsnd : j = g.second
  · subst j; rw [act_second]; simp [inner_mix_right, ho, ifst, isnd]
  rw [act_other _ _ _ jfst jsnd]; exact ho i j

omit [Fintype ι] in
private lemma gate_mass (g : GivensGate ι) (M : ι → ι → ℝ) (j : ι) :
    (act g M g.first j) ^ 2 + (act g M g.second j) ^ 2 =
    (M g.first j) ^ 2 + (M g.second j) ^ 2 := by
  rw [act_first, act_second]
  unfold mix
  linear_combination ((M g.first j)^2 + (M g.second j)^2) * (sin_sq_add_cos_sq g.angle)

private lemma row_mass (M : ι → ι → ℝ) (ho : Orth M) (i : ι) : ∑ j, (M i j)^2 = 1 := by
  simpa [innerRow, pow_two] using ho i i

lemma gate_entropy (g : GivensGate ι) (M : ι → ι → ℝ) (ho : Orth M) :
    phi (act g M) ≤ phi M + 2 * log 2 := by
  let f (i : ι) := ∑ j, (h ((act g M i j)^2) - h ((M i j)^2))
  have hchange : phi (act g M) - phi M = ∑ i, f i := by
    simp only [phi, f, Finset.sum_sub_distrib]
  have hsum : (∑ i, f i) = f g.first + f g.second := by
    rw [← Finset.sum_subset (Finset.subset_univ ({g.first, g.second} : Finset ι))]
    · simp [g.distinct]
    · intro i _ hi
      simp at hi
      simp [f, act_other g M i hi.1 hi.2]
  rw [← sub_le_iff_le_add', hchange, hsum]
  unfold f
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j, ((M g.first j)^2 + (M g.second j)^2) * log 2 := by
      apply Finset.sum_le_sum
      intro j _
      linarith only [pair_bound (gate_mass g M j)]
    _ = 2 * log 2 := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, row_mass M ho, row_mass M ho]; ring

noncomputable def runOn (gates : List (GivensGate ι)) (M : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => runCircuit gates (fun r => M r j) i

theorem circuit_entropy (gates : List (GivensGate ι)) (M : ι → ι → ℝ) (ho : Orth M) :
    phi (runOn gates M) ≤ phi M + 2 * (gates.length : ℝ) * log 2 := by
  induction gates generalizing M with
  | nil => simp; exact le_rfl
  | cons g gs ih =>
    change phi (runOn gs (act g M)) ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih (act g M) (act_orth g M ho), gate_entropy g M ho]

/-- Splitting mass uniformly over a Walsh block adds exactly the logarithm
of its dimension times that mass. The zero-mass case is included. -/
lemma h_flat (x : ℝ) (k : ℕ) :
    (2 : ℝ)^k * h (x * (1 / (2 : ℝ)^k)) = h x + x * k * log 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : (2 : ℝ)^k ≠ 0 := by positivity
  rw [← mul_div_assoc, mul_one, h, h, log_div hx hp, log_pow]
  field_simp
  ring

lemma row_phi (k : ℕ) (α : ℝ) (i : PhysicalIndex k) :
    (∑ j, h (targetEntry k α i j ^ 2)) =
      h (cos α ^ 2) + h (sin α ^ 2) + sin α ^ 2 * k * log 2 := by
  rw [Fintype.sum_sum_type]
  cases i <;>
    simp [targetEntry, mul_pow, walsh_sq, -one_div, apply_ite, ite_pow, WalshIndex,
      h_flat] <;> ring

lemma target_phi (k : ℕ) (α : ℝ) :
    phi (targetEntry k α) =
      (2 * (2 : ℝ)^k) * (h (cos α ^ 2) + h (sin α ^ 2) + sin α ^ 2 * k * log 2) := by
  unfold phi
  simp_rw [row_phi]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [PhysicalIndex, WalshIndex, Fintype.card_sum, two_mul]

/-- Moving between the two prescribed angles interchanges the masses of a
row's diagonal coordinate and its Walsh block. -/
lemma target_phi_shift (k : ℕ) (α : ℝ) :
    phi (targetEntry k (α + (π / 4 - α / 2))) - phi (targetEntry k (π / 4 - α / 2)) =
      (2 * (2 : ℝ)^k) * k * sin α * log 2 := by
  let β := π / 4 - α / 2
  have hs : sin β ^ 2 = 1/2 - sin α / 2 := by
    rw [sin_sq_eq_half_sub, show 2 * β = π / 2 - α by unfold β; ring, cos_pi_div_two_sub]
  have hc : cos β ^ 2 = 1/2 + sin α / 2 := by linarith [sin_sq_add_cos_sq β]
  have ht : α + (π / 4 - α / 2) = π / 2 - β := by unfold β; ring
  rw [target_phi, target_phi, ht, cos_pi_div_two_sub, sin_pi_div_two_sub]
  change (2 * (2 : ℝ)^k) * (h (sin β ^ 2) + h (cos β ^ 2) + cos β ^ 2 * k * log 2) -
      (2 * (2 : ℝ)^k) * (h (cos β ^ 2) + h (sin β ^ 2) + sin β ^ 2 * k * log 2) = _
  rw [hs, hc]
  ring

end FourierLowerBound.Entropy

namespace FourierLowerBound

open Entropy

/-- The shifted matrix entropy bound, valid for every exact gate word.
Here the full width is `2 * 2^k`, so `k` is the logarithm of half the width. -/
theorem physical_entropy_lower_bound (k : ℕ) (α : ℝ) (_hα : 0 < α) (_hα₁ : α ≤ Real.pi / 4)
    (gates : List (GivensGate (PhysicalIndex k))) (hcompute : ComputesTarget k α gates) :
    (2 * (2 : ℝ)^k) * (k : ℝ) * Real.sin α ≤ 2 * (gates.length : ℝ) := by
  let β := Real.pi / 4 - α / 2
  have ho : Orth (targetEntry k β) := target_orthogonal k β
  have hr : runOn gates (targetEntry k β) = targetEntry k (α + β) := by
    funext i j
    exact (hcompute (fun r => targetEntry k β r j) i).trans (target_mul k α β i j)
  have he := circuit_entropy gates (targetEntry k β) ho
  rw [hr, ← sub_le_iff_le_add', show β = Real.pi / 4 - α / 2 from rfl, target_phi_shift] at he
  exact le_of_mul_le_mul_right he (Real.log_pos (by norm_num))

end FourierLowerBound
