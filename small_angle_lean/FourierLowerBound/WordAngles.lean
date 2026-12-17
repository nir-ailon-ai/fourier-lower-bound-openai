module
public import FourierLowerBound.ShiftDet
public import FourierLowerBound.UnitSpectrum
public import FourierLowerBound.CircuitShift

@[expose] public section

/-! Positive angular cost for the physical word. The induction runs from
the end of the gate list towards the beginning. One phase for each wire
already visited is held aside at the input of the suffix. Only repeated
visits contribute to the angular cost of the residual unitary. -/

namespace FourierLowerBound.V2
open Real Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def phaseEigen (γ : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => Complex.exp ((γ i : ℂ) * Complex.I)

private def AngleCost (A : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  ∃ (U : Matrix ι ι ℂ) (γ : ι → ℝ), U ∈ unitaryGroup ι ℂ ∧
    (∀ i, γ i ∈ Set.Ico 0 (2*π)) ∧ (∑ i, γ i) ≤ c ∧ A = U * phaseEigen γ * Uᴴ

private lemma star_unitary {A : Matrix ι ι ℂ} (ha : A ∈ unitaryGroup ι ℂ) :
    Aᴴ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp ha

private lemma AngleCost.conjugate {A R : Matrix ι ι ℂ} {c : ℝ} (ha : AngleCost A c)
    (hr : R ∈ unitaryGroup ι ℂ) : AngleCost (Rᴴ * A * R) c := by
  obtain ⟨U, γ, hu, hγ, hc, he⟩ := ha
  refine ⟨Rᴴ * U, γ, (unitaryGroup ι ℂ).mul_mem (star_unitary hr) hu, hγ, hc, ?_⟩
  rw [he, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

private lemma AngleCost.unitary {A : Matrix ι ι ℂ} {c : ℝ} (ha : AngleCost A c) :
    A ∈ unitaryGroup ι ℂ := by
  obtain ⟨U, γ, hu, _, _, he⟩ := ha
  have hd : phaseEigen γ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseEigen,
      diagonal_conjTranspose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  rw [he]
  exact (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hu hd) (star_unitary hu)

private def shiftBound (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) : Prop :=
  ∀ {A : Matrix ι ι ℂ} {c : ℝ}, AngleCost A c → ∀ j : ι,
    AngleCost (A * shiftDiag j (Complex.exp ((t : ℂ) * Complex.I))) (c + t)

private def maskPhase (T : Finset ι) (t : ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => if i ∈ T then Complex.exp ((t : ℂ) * Complex.I) else 1

private def Held (V : Matrix ι ι ℂ) (T : Finset ι) (m t : ℝ) : Prop :=
  ∃ A, AngleCost A ((m - T.card) * t) ∧ V = A * maskPhase T t

private lemma Held.addShift {V : Matrix ι ι ℂ} {T : Finset ι} {m t : ℝ} (hv : Held V T m t)
    (hb : shiftBound ι t) (j : ι) :
    Held (V * shiftDiag j (Complex.exp ((t : ℂ) * Complex.I))) (insert j T) (m+1) t := by
  obtain ⟨A, ha, he⟩ := hv
  rw [he, Matrix.mul_assoc]
  by_cases hj : j ∈ T
  · rw [Finset.insert_eq_of_mem hj]
    refine ⟨A * shiftDiag j (Complex.exp ((t : ℂ) * Complex.I)), ?_, ?_⟩
    · rw [show (m + 1 - (T.card:ℝ)) * t = (m - (T.card:ℝ)) * t + t by ring]
      exact hb ha j
    · rw [Matrix.mul_assoc, maskPhase, shiftDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      funext i
      exact mul_comm _ _
  · refine ⟨A, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
        add_sub_add_right_eq_sub]
      exact ha
    · rw [maskPhase, shiftDiag, diagonal_mul_diagonal, maskPhase]
      congr 2
      funext i
      by_cases hi : i = j
      · subst i; simp [hj]
      · simp [hi]

private lemma Held.gate {V : Matrix ι ι ℂ} {T : Finset ι} {m t : ℝ} (hv : Held V T m t)
    (hb : shiftBound ι t) (g : GivensGate ι) :
    Held ((rotation g)ᴴ * V * delay g t * rotation g)
      (insert g.first (insert g.second T)) (m + 2) t := by
  let S := insert g.first (insert g.second T)
  have hr : maskPhase S t * rotation g = rotation g * maskPhase S t := by
    ext i j
    rw [maskPhase, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i = g.first ∨ i = g.second
    · have his : i ∈ S := by simp [S]; tauto
      by_cases hjs : j ∈ S
      · rw [ite_eq_left his, ite_eq_left hjs, mul_comm]
      · have hf : g.first ≠ j := by intro he; subst j; simp [S] at hjs
        have hs : g.second ≠ j := by intro he; subst j; simp [S] at hjs
        rcases hi with rfl | rfl <;>
          simp [rotation, Entropy.act, GivensGate.apply, g.distinct.symm, hf, hs]
    · push Not at hi
      by_cases hij : i = j
      · subst j; rw [mul_comm]
      · simp [rotation, Entropy.act, GivensGate.apply, hi.1, hi.2, hij]
  have hd : delay g t =
      shiftDiag g.second (Complex.exp ((t:ℂ) * Complex.I)) *
        shiftDiag g.first (Complex.exp ((t:ℂ) * Complex.I)) := by
    rw [delay, shiftDiag, shiftDiag, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = g.first
    · subst i; simp [g.distinct, mul_comm Complex.I]
    · simp [hi, mul_comm Complex.I]
  have hh := ((hv.addShift hb g.second).addShift hb g.first)
  rw [Matrix.mul_assoc, ← hd, show m + 1 + 1 = m + 2 by ring] at hh
  obtain ⟨A, ha, he⟩ := hh
  refine ⟨(rotation g)ᴴ * A * rotation g, ha.conjugate (rotation_unitary g), ?_⟩
  rw [Matrix.mul_assoc (rotation g)ᴴ V, he]
  simp only [Matrix.mul_assoc, ← hr, S]

private lemma held_word (gs : List (GivensGate ι)) {t : ℝ} (hb : shiftBound ι t) :
    Held ((phasedWord 0 gs)ᴴ * phasedWord t gs) (touchedCoordinates gs).toFinset
      (2 * (gs.length : ℝ)) t := by
  induction gs with
  | nil =>
    refine ⟨1, ⟨1, fun _ => 0, (unitaryGroup ι ℂ).one_mem, ?_, ?_, ?_⟩, ?_⟩
    · intro i; exact ⟨le_rfl, by positivity⟩
    · simp [touchedCoordinates]
    · simp [phaseEigen]
    · simp [phasedWord, touchedCoordinates, maskPhase]
  | cons g gs ih =>
    have hd : delay g 0 = 1 := by simp [delay]
    rw [phasedWord, phasedWord, hd, Matrix.mul_one, Matrix.conjTranspose_mul]
    have hx := ih.gate hb g
    simp only [Matrix.mul_assoc, touchedCoordinates, List.flatMap_cons, List.cons_append,
      List.nil_append, List.toFinset_cons, List.length_cons, Nat.cast_succ,
      mul_add, mul_one] at hx ⊢
    exact hx

private lemma positive_spectrum (A : Matrix ι ι ℂ) (ha : A ∈ unitaryGroup ι ℂ) :
    ∃ (U : Matrix ι ι ℂ) (γ : ι → ℝ), U ∈ unitaryGroup ι ℂ ∧
      (∀ i, γ i ∈ Set.Ico 0 (2*π)) ∧ A = U * phaseEigen γ * Uᴴ := by
  obtain ⟨U, θ, hu, he, hθ⟩ := unitary_spectrum A ha
  let γ := fun i => if θ i < 0 then θ i + 2*π else θ i
  refine ⟨U, γ, hu, ?_, ?_⟩
  · intro i
    have ⟨h₁,h₂⟩ := hθ i
    unfold γ
    split <;> constructor <;> linarith [pi_pos]
  have hd : phaseEigen γ = Uᴴ * A * U := by
    rw [he, phaseEigen]
    congr 1
    funext i
    unfold γ
    split
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rfl
  have huu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  rw [hd, Matrix.mul_assoc U _ Uᴴ, Matrix.mul_assoc _ U Uᴴ, huu,
    Matrix.mul_one, ← Matrix.mul_assoc, huu, Matrix.one_mul]

private lemma shift_bound {t : ℝ} (ht : 0 < t) (ht' : t < 2*π) : shiftBound ι t := by
  intro A c ha j
  let η := Complex.exp ((t : ℂ) * Complex.I)
  have hd : shiftDiag j η ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, shiftDiag,
      diagonal_conjTranspose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = j <;>
      simp [hi, η, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  have hua := ha.unitary
  obtain ⟨U, γ, hu, hγ, hc, he⟩ := ha
  obtain ⟨U', γ', hu', hγ', he'⟩ := positive_spectrum _
    ((unitaryGroup ι ℂ).mul_mem hua hd)
  refine ⟨U', γ', hu', hγ', ?_, he'⟩
  refine (shift_sum γ γ' hγ hγ' t ht ht' ?_).trans (add_le_add_left hc t)
  intro z hz
  obtain ⟨a, b, hab, e⟩ := shift_det A hua z hz j
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [← diagonalized_det A U hu _ he z]
    simpa [shiftDiag] using e 1
  · rw [← diagonalized_det _ U' hu' _ he' z]
    exact e η

/-- A circuit touching every wire has a relative word with one compulsory
delay t on each spectral direction. The nonnegative angular excess costs
at most t per additional visit, counting two visits for each gate. -/
theorem word_angles (gs : List (GivensGate ι)) (htouch : ∀ i, i ∈ touchedCoordinates gs)
    (t : ℝ) (ht : 0 < t) (ht' : t < 2 * π) :
    ∃ (U : Matrix ι ι ℂ) (γ : ι → ℝ), U ∈ unitaryGroup ι ℂ ∧
      (∀ i, γ i ∈ Set.Ico 0 (2*π)) ∧
      (∑ i, γ i) ≤ (2 * (gs.length : ℝ) - (Fintype.card ι : ℝ)) * t ∧
      Uᴴ * ((phasedWord 0 gs)ᴴ * phasedWord t gs) * U =
        diagonal (fun i => Complex.exp (((γ i + t : ℝ) : ℂ) * Complex.I)) := by
  have hs : (touchedCoordinates gs).toFinset = Finset.univ := by
    ext i
    simp [htouch]
  have hh := held_word gs (shift_bound ht ht')
  rw [hs] at hh
  obtain ⟨A, ⟨U, γ, hu, hγ, hc, he⟩, hv⟩ := hh
  rw [Finset.card_univ] at hc
  refine ⟨U, γ, hu, hγ, hc, ?_⟩
  have huu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hd : maskPhase (Finset.univ : Finset ι) t =
      Complex.exp ((t:ℂ)*Complex.I) • (1 : Matrix ι ι ℂ) := by
    simp [maskPhase, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  rw [hv, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, he,
    ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, huu, Matrix.one_mul,
    Matrix.mul_assoc, huu, Matrix.mul_one, phaseEigen, ← Matrix.diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]

end
end FourierLowerBound.V2
