module

public import FourierLowerBound.Perturb
public import FourierLowerBound.Physical

@[expose] public section
namespace FourierLowerBound.V2
open Real Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_diagonal_bound (A : Matrix ι ι ℂ) (ha : A ∈ unitaryGroup ι ℂ)
    (i : ι) : ‖A i i‖ ≤ 1 := by
  have e := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (Matrix.mem_unitaryGroup_iff.mp ha)
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at e
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => ‖A i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [h]

theorem unitary_trace_test (X : Matrix ι ι ℂ) (hx : X ∈ unitaryGroup ι ℂ) : TraceTest X := by
  intro A ha B hb
  exact unitary_diagonal_bound _ ((unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem ha hx) hb)

theorem rotation_apply (g : GivensGate ι) (x : ι → ℝ) :
    rotation g *ᵥ (fun i => (x i : ℂ)) = fun i => (g.apply x i : ℂ) := by
  funext i
  by_cases h : i = g.first
  · subst i
    simp [mulVec, dotProduct, rotation, Entropy.act, GivensGate.apply, mul_ite, ite_mul,
      add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal]
  by_cases e : i = g.second
  · subst i
    simp [mulVec, dotProduct, rotation, Entropy.act, GivensGate.apply, mul_ite, ite_mul,
      g.distinct.symm, add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal]
  simp [mulVec, dotProduct, rotation, Entropy.act, GivensGate.apply, h, e, ite_mul, apply_ite Complex.ofReal]

theorem untagged_apply (gs : List (GivensGate ι)) (x : ι → ℝ) :
    phasedWord 0 gs *ᵥ (fun i => (x i : ℂ)) = fun i => (runCircuit gs x i : ℂ) := by
  induction gs generalizing x with
  | nil => rw [phasedWord, Matrix.one_mulVec]; rfl
  | cons g gs ih =>
    have hd : delay g 0 = 1 := by simp [delay]
    rw [phasedWord, hd, Matrix.mul_one, ← Matrix.mulVec_mulVec, rotation_apply, ih]
    rfl

abbrev PMat (k : ℕ) := Matrix (PhysicalIndex k) (PhysicalIndex k) ℂ

def targetSign (k : ℕ) : PMat k :=
  Matrix.of fun i j => -Complex.I * (targetEntry k (π/2) i j : ℂ)

theorem targetSign_unitary (k : ℕ) : targetSign k ∈ unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  have e := congrArg Complex.ofReal (target_orthogonal k (π/2) i j)
  have e' (a b : ℝ) : (-Complex.I * a) * star (-Complex.I * b) = (a : ℂ) * b := by
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, neg_mul, Complex.I_mul_I]; ring
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [targetSign, Matrix.conjTranspose_apply, Matrix.of_apply, e']
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using e

theorem targetSign_star (k : ℕ) : (targetSign k)ᴴ = targetSign k := by
  ext i j
  simp only [Matrix.conjTranspose_apply, targetSign, Matrix.of_apply, Complex.star_def, map_mul,
    map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  rw [target_transpose]
  cases i <;> cases j <;> simp [targetEntry]

theorem untagged_eq {k : ℕ} {α : ℝ} {gs : List (GivensGate (PhysicalIndex k))}
    (hc : ComputesTarget k α gs) :
    phasedWord 0 gs = (cos α : ℂ) • (1 : PMat k) + (Complex.I * sin α) • targetSign k := by
  ext i j
  have hx := congrFun (untagged_apply gs (fun r => if r = j then 1 else 0)) i
  rw [hc] at hx
  simp [Matrix.mulVec, dotProduct, mul_ite, apply_ite Complex.ofReal] at hx
  rw [hx]
  cases i <;> cases j <;>
    simp [targetSign, targetEntry, Matrix.one_apply, apply_ite Complex.ofReal, mul_ite, Complex.ext_iff]

omit [DecidableEq ι] in
private theorem trace_real {X : Matrix ι ι ℂ} (h : Xᴴ = X) : (trace X).im = 0 := by
  have e := Matrix.trace_conjTranspose X
  rw [h, Complex.star_def] at e
  have j := congrArg Complex.im e
  simp only [Complex.conj_im] at j
  linarith

theorem untagged_pairing {k : ℕ} {α : ℝ} {gs : List (GivensGate (PhysicalIndex k))}
    (hc : ComputesTarget k α gs) {X : PMat k} (hx : Xᴴ = X) :
    (trace (X * phasedWord 0 gs)).im = sin α * (trace (X * targetSign k)).re := by
  rw [untagged_eq hc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, trace_real hx]; ring

theorem perturb_im (gs : List (GivensGate ι)) (t : ℝ) (X : Matrix ι ι ℂ)
    (hx : TraceTest X) :
    |(trace (X * phasedWord t gs)).im - (trace (X * phasedWord 0 gs)).im| ≤
      2 * (gs.length : ℝ) * |t| := by
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (perturb_pairing gs t X hx)

/-- Spectral data still needed for the central estimate. At each time the
Hermitian sign H of the imaginary part is a contraction, gives the score,
and does at least as well as the fixed target sign in the trace pairing.
No estimate on variation with time is assumed. -/
def CoreData (k : ℕ) (_α : ℝ) (gs : List (GivensGate (PhysicalIndex k)))
    (D : ℝ → ℝ) : Prop :=
  ∀ t, ∃ H : PMat k, Hᴴ = H ∧ TraceTest H ∧
    (trace (H * targetSign k)).re = width k * D t ∧
    (trace (targetSign k * phasedWord t gs)).im ≤ (trace (H * phasedWord t gs)).im

theorem core_estimate {k : ℕ} {α : ℝ} {gs : List (GivensGate (PhysicalIndex k))}
    {D : ℝ → ℝ} (ha : 0 < α) (ha' : α ≤ π/4) (hc : ComputesTarget k α gs)
    (h : CoreData k α gs D) (t : ℝ) :
    1 - 2 * visits k gs.length * |t| / sin α ≤ D t := by
  obtain ⟨H, hh, ht, hd, hmax⟩ := h t
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hw := width_pos k
  have he := Matrix.mem_unitaryGroup_iff.mp (targetSign_unitary k)
  rw [Matrix.star_eq_conjTranspose, targetSign_star] at he
  have h₁ := (abs_le.mp (perturb_im gs t H ht)).2
  have h₂ := (abs_le.mp (perturb_im gs t (targetSign k)
    (unitary_trace_test _ (targetSign_unitary k)))).1
  have hcard : (trace (1 : PMat k)).re = width k := by
    rw [Matrix.trace_one, Complex.natCast_re]
    simp [PhysicalIndex, WalshIndex, width, two_mul]
  rw [untagged_pairing hc hh, hd] at h₁
  rw [untagged_pairing hc (targetSign_star k), he, hcard] at h₂
  unfold visits
  field_simp
  linarith only [h₁, h₂, hmax]

end
end FourierLowerBound.V2
