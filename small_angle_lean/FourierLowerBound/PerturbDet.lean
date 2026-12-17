module

public import FourierLowerBound.PerturbCore
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! The determinant of the tagged physical circuit. Factoring a gate
into two half-angle gates avoids a choice of orientation for a reindexing
of its active coordinates. -/
namespace FourierLowerBound.V2
open Real Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def halfGate (g : GivensGate ι) : GivensGate ι :=
  ⟨g.first, g.second, g.distinct, g.angle/2⟩

omit [Fintype ι] in
private theorem half_apply (g : GivensGate ι) (x : ι → ℝ) :
    (halfGate g).apply ((halfGate g).apply x) = g.apply x := by
  have hc := cos_add (g.angle/2) (g.angle/2)
  have hs := sin_add (g.angle/2) (g.angle/2)
  rw [add_halves] at hc hs
  funext i
  by_cases h : i = g.first
  · subst i
    simp only [halfGate, GivensGate.apply, ↓reduceIte, g.distinct.symm, hc, hs]
    ring
  by_cases h' : i = g.second
  · subst i
    simp only [halfGate, GivensGate.apply, ↓reduceIte, g.distinct.symm, hc, hs]
    ring
  simp [halfGate, GivensGate.apply, h, h']

private theorem split_rotation (g : GivensGate ι) :
    rotation g = rotation (halfGate g) * rotation (halfGate g) := by
  ext i j
  let x : ι → ℝ := fun r => if r = j then 1 else 0
  have e : rotation g *ᵥ (fun r => (x r : ℂ)) =
      (rotation (halfGate g) * rotation (halfGate g)) *ᵥ (fun r => (x r : ℂ)) := by
    rw [← Matrix.mulVec_mulVec, rotation_apply, rotation_apply, rotation_apply, half_apply]
  simpa [x, Matrix.mulVec, dotProduct, mul_ite, apply_ite Complex.ofReal] using congrFun e i

theorem det_rotation (g : GivensGate ι) : (rotation g).det = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (rotation_unitary (halfGate g))
  have ha : star (rotation (halfGate g)) = (rotation (halfGate g))ᵀ := by
    ext i j
    simp [rotation]
  rw [ha] at h
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  rw [split_rotation, Matrix.det_mul]
  exact he

theorem det_delay (g : GivensGate ι) (t : ℝ) :
    (delay g t).det = Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) := by
  rw [delay, Matrix.det_diagonal, ← Finset.prod_subset
    (Finset.subset_univ ({g.first, g.second} : Finset ι))]
  · simp [g.distinct]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact ite_eq_right hi

theorem det_phasedWord (gs : List (GivensGate ι)) (t : ℝ) :
    (phasedWord t gs).det = Complex.exp (((2 * (gs.length : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  induction gs with
  | nil => simp [phasedWord]
  | cons g gs ih =>
    rw [phasedWord, det_mul, det_mul, ih, det_rotation, mul_one, det_delay,
      ← Complex.exp_add, ← Complex.exp_add, List.length_cons]
    congr 1
    push_cast
    ring

end FourierLowerBound.V2
