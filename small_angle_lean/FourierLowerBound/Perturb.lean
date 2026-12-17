module
public import FourierLowerBound.Entropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
@[expose] public section
namespace FourierLowerBound.V2
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rotation (g : GivensGate ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ((Entropy.act g (fun a b => if a = b then 1 else 0) i j : ℝ) : ℂ)

theorem rotation_unitary (g : GivensGate ι) : rotation g ∈ unitaryGroup ι ℂ := by
  let E : ι → ι → ℝ := fun a b => if a = b then 1 else 0
  have h : Entropy.Orth E := by
    intro i j
    simp [Entropy.innerRow, E]
  have hr := Entropy.act_orth g E h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  have hi := congrArg Complex.ofReal (hr i j)
  simpa [rotation, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Entropy.innerRow, apply_ite] using hi

def delay (g : GivensGate ι) (t : ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => if i = g.first ∨ i = g.second then Complex.exp (Complex.I * t) else 1

theorem delay_unitary (g : GivensGate ι) (t : ℝ) : delay g t ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, delay,
    diagonal_conjTranspose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split
  · rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_I_mul_ofReal]; norm_num
  · simp

def phasedWord (t : ℝ) : List (GivensGate ι) → Matrix ι ι ℂ
  | [] => 1
  | g :: gs => phasedWord t gs * delay g t * rotation g

theorem phasedWord_unitary (t : ℝ) (gs : List (GivensGate ι)) :
    phasedWord t gs ∈ unitaryGroup ι ℂ := by
  induction gs with
  | nil => exact (unitaryGroup ι ℂ).one_mem
  | cons g gs ih =>
    exact (unitaryGroup ι ℂ).mul_mem
      ((unitaryGroup ι ℂ).mul_mem ih (delay_unitary g t)) (rotation_unitary g)

/-- Diagonal entries stay bounded by one in any pair of unitary bases. -/
def TraceTest (X : Matrix ι ι ℂ) : Prop :=
  ∀ A ∈ unitaryGroup ι ℂ, ∀ B ∈ unitaryGroup ι ℂ, ∀ i, ‖(A * X * B) i i‖ ≤ 1

theorem single_delay_bound (A : Matrix ι ι ℂ) (ha : ∀ i, ‖A i i‖ ≤ 1)
    (g : GivensGate ι) (t : ℝ) :
    ‖trace (A * delay g t) - trace A‖ ≤ 2 * |t| := by
  let d (i : ι) := (A * delay g t) i i - A i i
  have e : trace (A * delay g t) - trace A = d g.first + d g.second := by
    rw [Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
    change ∑ i, d i = _
    rw [← Finset.sum_subset (Finset.subset_univ ({g.first, g.second} : Finset ι))]
    · simp [g.distinct]
    · intro i _ hi
      simp at hi
      simp [d, delay, Matrix.mul_diagonal, hi.1, hi.2]
  have hb (i : ι) (hi : i = g.first ∨ i = g.second) : ‖d i‖ ≤ |t| := by
    simp only [d, delay, Matrix.mul_diagonal, ite_eq_left hi]
    rw [← mul_sub_one, norm_mul]
    have hx := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [Real.norm_eq_abs] at hx
    exact (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)).trans (by simpa using hx)
  rw [e, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb _ (Or.inl rfl)) (hb _ (Or.inr rfl)))

theorem perturb_pairing (gs : List (GivensGate ι)) (t : ℝ) (X : Matrix ι ι ℂ)
    (hX : TraceTest X) :
    ‖trace (X * phasedWord t gs) - trace (X * phasedWord 0 gs)‖ ≤
      2 * (gs.length : ℝ) * |t| := by
  induction gs generalizing X with
  | nil => simp [phasedWord]
  | cons g gs ih =>
    have h₀ : delay g 0 = 1 := by simp [delay]
    have hr := rotation_unitary g
    have htest : TraceTest (rotation g * X) := by
      intro A ha B hb i
      rw [← Matrix.mul_assoc]
      exact hX _ ((unitaryGroup ι ℂ).mul_mem ha hr) _ hb i
    have h₁ := single_delay_bound _ (hX _ hr _ (phasedWord_unitary t gs)) g t
    have h₂ := ih _ htest
    rw [phasedWord, phasedWord, h₀, Matrix.mul_one,
      ← Matrix.mul_assoc X _ (rotation g), trace_mul_cycle X _ (rotation g),
      ← Matrix.mul_assoc X _ (rotation g), trace_mul_cycle X _ (rotation g), ← Matrix.mul_assoc,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize trace (rotation g * X * phasedWord t gs * delay g t) = a at *
    generalize trace (rotation g * X * phasedWord t gs) = b at *
    generalize trace (rotation g * X * phasedWord 0 gs) = c at *
    rw [show a - c = (a - b) + (b - c) by ring]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end
end FourierLowerBound.V2
