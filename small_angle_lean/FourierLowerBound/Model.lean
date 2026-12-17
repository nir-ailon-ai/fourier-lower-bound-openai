module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact real in-place gate semantics. No angle or precision restrictions. -/
namespace FourierLowerBound

structure GivensGate (ι : Type*) where
  first : ι
  second : ι
  distinct : first ≠ second
  angle : ℝ

namespace GivensGate
variable {ι : Type*} [DecidableEq ι]

noncomputable def apply (g : GivensGate ι) (x : ι → ℝ) : ι → ℝ := fun i =>
  if i = g.first then
    Real.cos g.angle * x g.first + Real.sin g.angle * x g.second
  else if i = g.second then
    -Real.sin g.angle * x g.first + Real.cos g.angle * x g.second
  else x i

def inverse (g : GivensGate ι) : GivensGate ι :=
  ⟨g.first, g.second, g.distinct, -g.angle⟩

@[simp] theorem apply_untouched (g : GivensGate ι) (x : ι → ℝ) (i : ι)
    (hi : i ≠ g.first) (hj : i ≠ g.second) : g.apply x i = x i := by
  simp [apply, hi, hj]

theorem inverse_apply (g : GivensGate ι) (x : ι → ℝ) :
    g.inverse.apply (g.apply x) = x := by
  funext i
  by_cases hi : i = g.first
  · subst i
    simp only [inverse, apply, ↓reduceIte, Ne.symm g.distinct,
      Real.cos_neg, Real.sin_neg]
    linear_combination (x g.first) * (Real.sin_sq_add_cos_sq g.angle)
  · by_cases hj : i = g.second
    · subst i
      simp only [inverse, apply, ↓reduceIte, Ne.symm g.distinct,
        Real.cos_neg, Real.sin_neg]
      linear_combination (x g.second) * (Real.sin_sq_add_cos_sq g.angle)
    · simp [inverse, apply, hi, hj]

end GivensGate

noncomputable def runCircuit {ι : Type*} [DecidableEq ι] (gates : List (GivensGate ι))
    (x : ι → ℝ) : ι → ℝ := gates.foldl (fun y g => g.apply y) x

abbrev WalshIndex (k : ℕ) := Fin k → Fin 2
abbrev PhysicalIndex (k : ℕ) := Sum (WalshIndex k) (WalshIndex k)

noncomputable def walshEntry (k : ℕ) (x y : WalshIndex k) : ℝ :=
  (-1 : ℝ) ^ (∑ i : Fin k, (x i).val * (y i).val) / Real.sqrt ((2 : ℝ) ^ k)

noncomputable def targetEntry (k : ℕ) (α : ℝ) :
    PhysicalIndex k → PhysicalIndex k → ℝ
  | .inl x, .inl y => if x = y then Real.cos α else 0
  | .inl x, .inr y => Real.sin α * walshEntry k x y
  | .inr x, .inl y => -Real.sin α * walshEntry k y x
  | .inr x, .inr y => if x = y then Real.cos α else 0

/-- Equality on every real input, so no approximation or finite precision enters. -/
def ComputesTarget (k : ℕ) (α : ℝ) (gates : List (GivensGate (PhysicalIndex k))) : Prop :=
  ∀ x : PhysicalIndex k → ℝ, ∀ i,
    runCircuit gates x i = ∑ j, targetEntry k α i j * x j

end FourierLowerBound
