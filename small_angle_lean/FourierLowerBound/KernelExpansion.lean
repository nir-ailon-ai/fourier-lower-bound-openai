module

public import FourierLowerBound.KernelHeight
public import FourierLowerBound.KernelNorm

@[expose] public section

/-! Finite cosine expansion for the centered sine window. Pair the two
strict triangular halves of the square, then sum along its diagonals. -/
namespace FourierLowerBound.V2
open Real Finset

private theorem symm_square (k : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i ∈ range k, ∑ j ∈ range k, f i j =
      (∑ i ∈ range k, f i i) + 2 * ∑ i ∈ range k, ∑ j ∈ range i, f i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : (∑ i ∈ range k, f i k) = ∑ i ∈ range k, f k i := by
      exact sum_congr rfl (fun i _ => hs i k)
    rw [sum_range_succ, sum_range_succ (f k)]
    simp_rw [sum_range_succ (fun j => f _ j) k]
    rw [sum_add_distrib, ih, eq, sum_range_succ]
    ring

/-- Change (i,j), j<i<k, into (u,j), 0≤j<u<k, by u=k-(i-j). -/
private theorem reindex_triangle (k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range k, ∑ j ∈ range i, f i j) =
      ∑ u ∈ range k, ∑ j ∈ range u, f (j + (k-u)) j := by
  rw [sum_sigma' (σ := fun _ => ℕ) _ _ f, sum_sigma' (σ := fun _ => ℕ)]
  apply sum_nbij' (fun a => ⟨k - (a.1 - a.2), a.2⟩)
    (fun a => ⟨a.2 + (k - a.1), a.2⟩)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨u,j⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at h
    have e : j + (k - (k - (i-j))) = i := by omega
    exact congrArg (fun a => (⟨a,j⟩ : (x : ℕ) × ℕ)) e
  · rintro ⟨u,j⟩ h
    simp only [mem_sigma, mem_range] at h
    have e : k - (j + (k-u) - j) = u := by omega
    exact congrArg (fun a => (⟨a,j⟩ : (x : ℕ) × ℕ)) e
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at h
    exact congrArg (fun a => f a j) (show i = j + (k - (k - (i-j))) by omega)

private noncomputable def pairTerm (k : ℕ) (t : ℝ) (i j : ℕ) : ℝ :=
  sin (π * i / k) * sin (π * j / k) * cos (((i : ℝ) - j) * t)

private theorem pairTerm_symm (k : ℕ) (t : ℝ) (i j : ℕ) :
    pairTerm k t i j = pairTerm k t j i := by
  unfold pairTerm
  rw [show ((j : ℝ) - i) * t = -(((i : ℝ) - j) * t) by ring, cos_neg, mul_comm (sin _) (sin _)]

private theorem W_square (k : ℕ) (t : ℝ) :
    W k t = (2 / (k : ℝ)) *
      (∑ i ∈ range k, ∑ j ∈ range k, pairTerm k t i j) / (2 * π) := by
  unfold W
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold pairTerm
  rw [show ((i : ℝ)-j)*t = ((i : ℝ)-k/2)*t - ((j : ℝ)-k/2)*t by ring, cos_sub]
  ring

private theorem reflected_coeff (k : ℕ) (hk : 0 < k) (t : ℝ) (u : ℕ) (hu : u < k) :
    (2 / (k : ℝ)) * (∑ j ∈ range u, pairTerm k t (j + (k-u)) j) =
      kernelCoeff k u * cos (((k : ℝ) - u) * t) := by
  unfold kernelCoeff
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  have e : π * ((↑(j + (k-u)) : ℝ)) / k = π - π * ((u : ℝ)-j) / k := by
    rw [Nat.cast_add, Nat.cast_sub hu.le]
    field_simp
    ring
  unfold pairTerm
  rw [e, sin_pi_sub, Nat.cast_add, Nat.cast_sub hu.le,
    show (j : ℝ) + ((k : ℝ) - u) - j = (k : ℝ) - u by ring,
    mul_comm (sin _) (sin _)]

theorem W_expansion_of_squares (k : ℕ) (hk : 34 ≤ k) (t : ℝ)
    (hn : (∑ j ∈ range k, sin (π * j / k)^2) = (k : ℝ)/2) :
    W k t = (1 + 2 * ∑ u ∈ Ico 2 k, kernelCoeff k u * cos (((k : ℝ) - u) * t)) /
      (2 * π) := by
  have hk0 : 0 < k := by omega
  rw [W_square, symm_square k (pairTerm k t) (pairTerm_symm k t),
    reindex_triangle, mul_add, mul_left_comm (2 / (k : ℝ)) 2]
  have diag : (2 / (k : ℝ)) * (∑ i ∈ range k, pairTerm k t i i) = 1 := by
    simp only [pairTerm, sub_self, zero_mul, cos_zero, mul_one, ← sq]
    rw [hn]
    field_simp
  rw [diag]
  have he : (2 / (k : ℝ)) * (∑ u ∈ range k, ∑ j ∈ range u,
      pairTerm k t (j + (k-u)) j) =
      ∑ u ∈ Ico 2 k, kernelCoeff k u * cos (((k : ℝ)-u)*t) := by
    rw [← sum_range_add_sum_Ico _ (show 2 ≤ k by omega)]
    have he0 : (∑ u ∈ range 2, ∑ j ∈ range u, pairTerm k t (j + (k-u)) j) = 0 := by
      simp [sum_range_succ, pairTerm]
    rw [he0, zero_add, Finset.mul_sum]
    exact sum_congr rfl (fun u hu => reflected_coeff k hk0 t u (mem_Ico.mp hu).2)
  rw [he]

theorem W_expansion (k : ℕ) (hk : 34 ≤ k) (t : ℝ) :
    W k t = (1 + 2 * ∑ u ∈ Ico 2 k, kernelCoeff k u * cos (((k : ℝ) - u) * t)) /
      (2 * π) :=
  W_expansion_of_squares k hk t (sine_squares k hk)

end FourierLowerBound.V2
