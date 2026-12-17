module

public import FourierLowerBound.CircuitLimit
public import FourierLowerBound.PerturbCore
public import FourierLowerBound.SignSeries

@[expose] public section

/-! Identify the physical Fejér sums with their finite spectral averages. -/
namespace FourierLowerBound.Circuit
noncomputable section
open V2 Real Matrix

variable (k : ℕ) (gs : List (GivensGate (PhysicalIndex k)))
    (htouch : ∀ i, i ∈ touchedCoordinates gs)
    (U : ℝ → PMat k) (θ : ℝ → PhysicalIndex k → ℝ)
    (hu : ∀ t, U t ∈ Matrix.unitaryGroup _ ℂ)
    (he : ∀ t, (U t)ᴴ * phasedWord t gs * U t =
      Matrix.diagonal fun i => Complex.exp ((θ t i : ℂ) * Complex.I))
    (hθ : ∀ t i, θ t i ∈ Set.Icc (-π) π)

/-- Signed weight of each spectral direction against the target sign. -/
def a (t : ℝ) (i : PhysicalIndex k) : ℝ :=
  (((U t)ᴴ * targetSign k * U t) i i).re

/-- Normalized spectral sign score, including the two jump values. -/
def D (t : ℝ) : ℝ :=
  (∑ i, a k U t i * Real.sign (sin (θ t i))) / (Fintype.card (PhysicalIndex k) : ℝ)

private theorem unitary_cancel {V : PMat k} (hv : V ∈ unitaryGroup _ ℂ) :
    V * Vᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hv

private theorem conjugate_mul {V : PMat k} (hv : V ∈ unitaryGroup _ ℂ)
    (M N : PMat k) :
    Vᴴ * (M * N) * V = (Vᴴ * M * V) * (Vᴴ * N * V) := by
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ V Vᴴ, unitary_cancel k hv, Matrix.mul_one]

private theorem conjugate_pow {V : PMat k} (hv : V ∈ unitaryGroup _ ℂ)
    (M : PMat k) (p : ℕ) :
    Vᴴ * M^p * V = (Vᴴ * M * V)^p := by
  induction p with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  | succ p ih =>
    rw [pow_succ, pow_succ, conjugate_mul k hv, ih]

private theorem generator_eq : generator k = Complex.I • targetSign k := by
  ext i j
  simp only [generator, targetSign, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

include hu in
theorem a_bound (t : ℝ) (i : PhysicalIndex k) : |a k U t i| ≤ 1 := by
  have hU : (U t)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hu t)
  exact (Complex.abs_re_le_norm _).trans
    (unitary_trace_test _ (targetSign_unitary k) _ hU _ (hu t) i)

private theorem diag_im (t : ℝ) (i : PhysicalIndex k) :
    (((U t)ᴴ * targetSign k * U t) i i).im = 0 := by
  have hs : ((U t)ᴴ * targetSign k * U t)ᴴ = (U t)ᴴ * targetSign k * U t := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, targetSign_star,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hi := congrArg (fun T => (T i i).im) hs
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
  linarith

include hu he in
theorem spectral_trace (t : ℝ) (p : ℕ) :
    (Matrix.trace (phasedWord t gs ^ p * generator k)).re =
      -(∑ i, a k U t i * sin (p * θ t i)) := by
  have htrace (M : PMat k) : Matrix.trace M = Matrix.trace ((U t)ᴴ * M * U t) := by
    rw [Matrix.trace_mul_cycle, unitary_cancel k (hu t), Matrix.one_mul]
  rw [generator_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.I_mul_re, htrace, conjugate_mul k (hu t), conjugate_pow k (hu t), he,
    Matrix.diagonal_pow, Matrix.trace, Complex.im_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hangle : (p : ℂ) * ((θ t i : ℂ) * Complex.I) =
      ((p * θ t i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Pi.pow_apply, ← Complex.exp_nat_mul, hangle,
    Complex.mul_im, diag_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, mul_comm]
  rfl

include htouch hu he hθ in
theorem spectral_limit : FejerLimit k gs (D k U θ) := by
  exact fejer_limit_of_sign k gs htouch (D k U θ) (a k U) θ
    (a_bound k U hu) hθ (fun _ => rfl) (spectral_trace k gs U θ hu he)
    signPoly_bound (fun _ h => signPoly_limit h)

end
end FourierLowerBound.Circuit
