module

public import FourierLowerBound.CircuitEval
public import FourierLowerBound.Fejer

@[expose] public section

/-!
# The two finite expansions of the Fejér score

The same real polynomial can be indexed by physical path length, as in
`V2.sigma`, or by powers of the tagged circuit, as in `sigma_trace`.
The proof uses both degree bounds to interchange the two triangular sums.
-/
namespace FourierLowerBound.Circuit
noncomputable section
open V2 Real
variable (k : ℕ) (gs : List (GivensGate (PhysicalIndex k)))

/-- Complexification of G = X_(π/2). -/
def generator : Matrix (PhysicalIndex k) (PhysicalIndex k) ℂ :=
  Matrix.of fun i j => (targetEntry k (π/2) i j : ℂ)

private def atom (d p : ℕ) : ℝ :=
  ∑ i : PhysicalIndex k, ∑ j : PhysicalIndex k,
    targetEntry k (π/2) j i * rowPower gs i p d j

private theorem power_re (p : ℕ) (t : ℝ) (i j : PhysicalIndex k) (D : ℕ)
    (hd : gs.length*p ≤ D) :
    ((phasedWord t gs ^ p) i j).re =
      ∑ d ∈ Finset.range (D+1), cos (↑d*t) * rowPower gs i p d j := by
  rw [← eval_power, ← show evalRow (Complex.exp (Complex.I * t)) (gs.length*p)
    (rowPower gs i p) j = ∑ d ∈ Finset.range (gs.length*p+1),
    Complex.exp (Complex.I * t)^d * (rowPower gs i p d j : ℂ) from rfl,
    evalRow_extend _ _ D _ (ends_power gs i p) hd, evalRow, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  have he : (d : ℂ) * (Complex.I * ↑t) = ((↑d*t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← Complex.exp_nat_mul, he, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem trace_re (p N : ℕ) (hp : p ≤ N) (t : ℝ) :
    (Matrix.trace (phasedWord t gs ^ p * generator k)).re =
      ∑ d ∈ Finset.range (gs.length*N+1), atom k gs d p * cos (↑d*t) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, generator, Matrix.of_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, atom, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (gs.length*N+1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := Finset.range (gs.length*N+1))]
  apply Finset.sum_congr rfl
  intro j _
  rw [power_re k gs p t i j (gs.length*N) (Nat.mul_le_mul_left _ hp), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem fejerWeight_zero (p N : ℕ) (h : N < p) : fejerWeight p N = 0 := by
  have he : (N:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast (show N+1 ≤ p by omega)
  have hle := (one_le_div (by positivity : 0 < (N:ℝ)+1)).mpr he
  exact max_eq_left (sub_nonpos.mpr hle)

private theorem fejerMode_sum (htouch : ∀ i, i ∈ touchedCoordinates gs) (d N : ℕ) :
    fejerMode k gs d N =
      -(∑ p ∈ Finset.range (N+1), fejerWeight p N * Walk.oddWeight p * atom k gs d p) /
        (Fintype.card (PhysicalIndex k) : ℝ) := by
  unfold fejerMode
  rw [Finset.sum_comm]
  congr 2
  apply Finset.sum_congr_of_eq_on_inter
  · intro p _ h
    have hp : N < p := by simp only [Finset.mem_range] at h; omega
    simp [fejerWeight_zero p N hp]
  · intro p _ h
    have hp : d < p := by simp only [Finset.mem_range] at h; omega
    simp [atom, fun i j => rowPower_below gs htouch i p d hp j]
  · intro p _ _
    simp only [atom, Finset.mul_sum, mul_assoc]

theorem sigma_trace (htouch : ∀ i, i ∈ touchedCoordinates gs) (N : ℕ) (t : ℝ) :
    sigma k gs N t = -(2 / (Fintype.card (PhysicalIndex k) : ℝ)) *
      ∑ p ∈ Finset.range (N+1), fejerWeight p N * Walk.oddWeight p *
        (Matrix.trace (phasedWord t gs ^ p * generator k)).re := by
  rw [sigma, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.zero_le _))]
  have hzero : fejerMode k gs 0 N = 0 := by simp [fejerMode, Walk.oddWeight]
  simp only [Finset.sum_range_one, hzero, zero_mul, sub_zero]
  have htrace (p : ℕ) (hp : p ∈ Finset.range (N+1)) :
      fejerWeight p N * Walk.oddWeight p *
        (Matrix.trace (phasedWord t gs ^ p * generator k)).re =
      ∑ d ∈ Finset.range (gs.length*N+1),
        fejerWeight p N * Walk.oddWeight p * (atom k gs d p * cos (↑d*t)) := by
    rw [trace_re k gs p N (Nat.le_of_lt_succ (Finset.mem_range.mp hp)) t, Finset.mul_sum]
  rw [Finset.sum_congr rfl htrace, Finset.sum_comm (s := Finset.range (N+1)),
    Finset.mul_sum, Finset.mul_sum (a := -(2 / (Fintype.card (PhysicalIndex k) : ℝ)))]
  apply Finset.sum_congr rfl
  intro d _
  rw [fejerMode_sum k gs htouch d N]
  simp_rw [← mul_assoc (fejerWeight _ _ * Walk.oddWeight _) (atom _ _ _ _), ← Finset.sum_mul]
  ring

end
end FourierLowerBound.Circuit
