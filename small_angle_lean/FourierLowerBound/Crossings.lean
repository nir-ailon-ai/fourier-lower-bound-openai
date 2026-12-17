module

public import FourierLowerBound.Comparison
public import FourierLowerBound.PhaseStep
public import FourierLowerBound.PhaseBudget
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
Counting the crossings in §7.3. At a pole match each principal argument
leaving at π to an entering value −π and match the other limiting arguments
by equality. On each intervening regular interval use the ordered arguments.
This produces a finite set of trajectories with no differentiability
assumption or fixed eigenvectors. We sum the advance along each trajectory
before counting crossings, an alternative to the moving positive part.
-/
namespace FourierLowerBound.V2
open Real

/-- Bookkeeping data from the regular intervals and the limiting multisets
at the poles. A final interval may have zero wraps. The physical determinant
exponent is q = n b. Only the start and terminal bounds on angles are used. -/
structure PhaseChain (n : ℕ) (b α t ℓ : ℝ) where
  steps : ℕ
  duration : ℕ → ℝ
  angle : ℕ → Fin n → ℝ
  advance : ℕ → Fin n → ℝ
  wraps : ℕ → Fin n → ℕ
  initial : ∀ j, angle 0 j ≤ α
  terminal : ∀ j, -π ≤ angle steps j
  elapsed : ∑ i ∈ Finset.range steps, duration i = t
  speed : ∀ i ∈ Finset.range steps, ∀ j, PhaseStep n (duration i) (advance i j)
  budget : ∀ i ∈ Finset.range steps,
    PhaseBudget (n * b) (duration i) (∑ j, advance i j)
  step : ∀ i ∈ Finset.range steps, ∀ j,
    advance i j = angle (i+1) j - angle i j + 2 * π * wraps i j
  count : (∑ j, ((∑ i ∈ Finset.range steps, wraps i j : ℕ) : ℝ)) = ℓ

namespace PhaseChain
variable {n : ℕ} {b α t ℓ : ℝ} (c : PhaseChain n b α t ℓ)

noncomputable def travel (j : Fin n) : ℝ := ∑ i ∈ Finset.range c.steps, c.advance i j

def turns (j : Fin n) : ℕ := ∑ i ∈ Finset.range c.steps, c.wraps i j

theorem total_travel : ∑ j, c.travel j = n * b * t := by
  unfold travel
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ Finset.range c.steps, n * b * c.duration i :=
      Finset.sum_congr rfl (fun i hi => phase_budget (c.budget i hi))
    _ = _ := by rw [← Finset.mul_sum, c.elapsed]

theorem travel_ge_time (j : Fin n) : t ≤ c.travel j := by
  apply c.elapsed.ge.trans
  exact Finset.sum_le_sum (fun i hi => speed_of_phaseStep (c.speed i hi j))

theorem travel_eq (j : Fin n) :
    c.travel j = c.angle c.steps j - c.angle 0 j + 2 * π * c.turns j := by
  unfold travel turns
  rw [Finset.sum_congr rfl (fun i hi => c.step i hi j),
    Finset.sum_add_distrib, Finset.sum_range_sub (fun i => c.angle i j),
    ← Finset.mul_sum, Nat.cast_sum]

/-- First charge π−α to each crossing. Then reserve t for each trajectory,
even if it never crosses, and discount each crossing by at most t. -/
theorem travel_charges (ha : 0 < α) (ht : 0 ≤ t) (j : Fin n) :
    (π-α) * c.turns j ≤ c.travel j ∧
    t + (π-α-t) * c.turns j ≤ c.travel j := by
  by_cases h : c.turns j = 0
  · rw [h, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    exact ⟨ht.trans (c.travel_ge_time j), c.travel_ge_time j⟩
  have h₁ : 1 ≤ (c.turns j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hcost : (π-α) * c.turns j ≤ c.travel j := by
    rw [c.travel_eq]
    linarith only [c.initial j, c.terminal j, mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ π+α by positivity)]
  exact ⟨hcost, by linarith only [hcost, mul_le_mul_of_nonneg_left h₁ ht]⟩

include c in
theorem total_charges (ha : 0 < α) (ht : 0 ≤ t) :
    (π-α) * ℓ ≤ n * b * t ∧ n * t + (π-α-t) * ℓ ≤ n * b * t := by
  have hcount : (∑ j, (c.turns j : ℝ)) = ℓ := c.count
  have h₀ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (c.travel_charges ha ht j).1)
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (c.travel_charges ha ht j).2)
  rw [← Finset.mul_sum, hcount, c.total_travel] at h₀
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount, c.total_travel,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  exact ⟨h₀, h₁⟩
end PhaseChain

/-- Both estimates in (30), valid even when t ≥ π−α. -/
theorem crossing_count {n : ℕ} {b α t ℓ : ℝ}
    (hn : 0 < n) (ha : 0 < α) (ha' : α ≤ π / 4) (ht : 0 ≤ t)
    (h : PhaseChain n b α t ℓ) :
    ℓ / n ≤ b*t/(π-α) ∧ ℓ / n ≤ (b-1)*t/(π-α) + b*t^2/(π-α)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < π - α := by linarith [pi_pos]
  have ⟨h₀,h₁⟩ := h.total_charges ha ht
  constructor
  · rw [div_le_div_iff₀ hn' hp]
    linarith
  · have v := mul_le_mul_of_nonneg_left h₁ hp.le
    have u := mul_le_mul_of_nonneg_left h₀ ht
    field_simp
    linarith only [u, v]

theorem score_from_crossings {n : ℕ} {b α t ℓ score : ℝ}
    (hn : 0 < n) (ha : 0 < α) (ha' : α ≤ π / 4) (ht : 0 ≤ t)
    (h : PhaseChain n b α t ℓ) (htrace : -2*ℓ / n ≤ score) :
    -(2*(b-1)/(π-α)*t + 2*b/(π-α)^2*t^2) ≤ score := by
  apply le_trans _ htrace
  calc
    _ = -2 * ((b-1)*t/(π-α) + b*t^2/(π-α)^2) := by ring
    _ ≤ -2 * (ℓ / n) := mul_le_mul_of_nonpos_left
      (crossing_count hn ha ha' ht h).2 (by norm_num)
    _ = _ := by ring

end FourierLowerBound.V2
