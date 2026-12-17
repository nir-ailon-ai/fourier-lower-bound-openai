module

public import FourierLowerBound.Model
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace FourierLowerBound

variable {ι : Type*} [DecidableEq ι]

def touchedCoordinates (gates : List (GivensGate ι)) : List ι :=
  gates.flatMap fun g => [g.first, g.second]

omit [DecidableEq ι] in
theorem touchedCoordinates_length (gates : List (GivensGate ι)) :
    (touchedCoordinates gates).length = 2 * gates.length := by
  induction gates with
  | nil => simp [touchedCoordinates]
  | cons g gs ih =>
    simp_all [touchedCoordinates, Nat.mul_add, Nat.add_comm]
    omega

theorem runCircuit_untouched (gates : List (GivensGate ι)) (i : ι)
    (hi : i ∉ touchedCoordinates gates) (x : ι → ℝ) :
    runCircuit gates x i = x i := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hsplit : i ≠ g.first ∧ i ≠ g.second ∧ i ∉ touchedCoordinates gs := by
      simpa [touchedCoordinates] using hi
    change runCircuit gs (g.apply x) i = x i
    rw [ih hsplit.2.2, g.apply_untouched x i hsplit.1 hsplit.2.1]

/-- If every coordinate changes on some input then at least `card ι / 2` gates
are needed. This uses exact gate semantics, with no rank axiom. -/
theorem coordinate_count_bound [Fintype ι] (gates : List (GivensGate ι))
    (hchange : ∀ i : ι, ∃ x : ι → ℝ, runCircuit gates x i ≠ x i) :
    Fintype.card ι ≤ 2 * gates.length := by
  have hcover : (Finset.univ : Finset ι) ⊆ (touchedCoordinates gates).toFinset := by
    intro i _
    apply List.mem_toFinset.mpr
    by_contra hi
    obtain ⟨x, hx⟩ := hchange i
    exact hx (runCircuit_untouched gates i hi x)
  have hcard := (Finset.card_le_card hcover).trans
    (List.toFinset_card_le (touchedCoordinates gates))
  simpa [touchedCoordinates_length] using hcard

theorem target_diagonal (k : ℕ) (α : ℝ) (i : PhysicalIndex k) :
    targetEntry k α i i = Real.cos α := by
  cases i <;> simp [targetEntry]

/-- An unconditional physical-circuit theorem for the entire allowed angle range.
It is the linear baseline, not the still-unformalized square-root theorem. -/
theorem physical_linear_lower_bound (k : ℕ) (α : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ Real.pi / 4)
    (gates : List (GivensGate (PhysicalIndex k)))
    (hcompute : ComputesTarget k α gates) :
    2 * 2 ^ k ≤ 2 * gates.length := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by
    linarith [Real.pi_pos])
  have hc : Real.cos α ≠ 1 := by
    intro hc
    have htrig := Real.sin_sq_add_cos_sq α
    rw [hc] at htrig
    nlinarith
  have hcount := coordinate_count_bound gates (fun i => by
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    have hvalue := hcompute (fun j => if j = i then 1 else 0) i
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, target_diagonal] at hvalue
    simpa [hvalue] using hc)
  simpa [PhysicalIndex, WalshIndex, Fintype.card_sum, Fintype.card_fun,
    Fintype.card_fin, two_mul] using hcount

end FourierLowerBound
