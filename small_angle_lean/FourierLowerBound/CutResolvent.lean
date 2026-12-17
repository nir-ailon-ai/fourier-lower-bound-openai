module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
The linear algebra of Section 7.1. At a fixed z absorb z in A and B.
Here R is the inverse of I-A, and insert is the insertion C* at the
final cuts. No regularity or diagonalizability assumption enters the
kernel equivalence, which works even at a pole.
-/
namespace FourierLowerBound.V2.Cut
noncomputable section
variable {𝕜 E F : Type*} [Field 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  (A R : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] E) (C : E →ₗ[𝕜] F)

/-- The negative feedback walk zW at seam -1. -/
def walk : E →ₗ[𝕜] E := A - B.comp C

/-- The input-to-output map M(z). -/
def signal : F →ₗ[𝕜] F := C.comp (R.comp B)

/-- In the chronological walk all open paths terminate after at most m steps. -/
def openInv (m : ℕ) : E →ₗ[𝕜] E := ∑ j ∈ Finset.range m, A ^ j

theorem openInv_left (m : ℕ) (h : A ^ m = 0) (x : E) :
    openInv A m (x - A x) = x := by
  change (openInv A m * (1-A)) x = x
  rw [openInv, geom_sum_mul_neg, h, sub_zero, one_apply_eq_self]

theorem openInv_right (m : ℕ) (h : A ^ m = 0) (y : E) :
    openInv A m y - A (openInv A m y) = y := by
  change ((1-A) * openInv A m) y = y
  rw [openInv, mul_neg_geom_sum, h, sub_zero, one_apply_eq_self]

variable (hleft : ∀ x, R (x - A x) = x) (hright : ∀ y, R y - A (R y) = y)
include hleft hright

/-- Compression by C is an isomorphism on the two pole spaces. -/
def kernelEquiv :
    LinearMap.ker (LinearMap.id - walk A B C) ≃ₗ[𝕜]
    LinearMap.ker (LinearMap.id + signal R B C) where
  toFun v := ⟨C v, by
    have hv : (v : E) - (A v - B (C v)) = 0 := v.property
    have hw : (v : E) - A v = -B (C v) := by
      rw [← sub_add] at hv
      exact eq_neg_of_add_eq_zero_left hv
    have hr := hleft v
    rw [hw, map_neg] at hr
    change C v + C (R (B (C v))) = 0
    exact eq_neg_iff_add_eq_zero.mp (by rw [← map_neg]; exact congrArg C hr.symm)⟩
  invFun x := ⟨-R (B x), by
    have hx : (x : F) + C (R (B x)) = 0 := x.property
    have hc : C (-R (B x)) = (x : F) := by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hx).symm
    change -R (B x) - (A (-R (B x)) - B (C (-R (B x)))) = 0
    rw [hc, map_neg]
    calc
      _ = B x - (R (B x) - A (R (B x))) := by abel
      _ = 0 := by rw [hright, sub_self]⟩
  left_inv v := by
    apply Subtype.ext
    have hv : (v : E) - (A v - B (C v)) = 0 := v.property
    have hw : (v : E) - A v = -B (C v) := by
      rw [← sub_add] at hv
      exact eq_neg_of_add_eq_zero_left hv
    change -R (B (C v)) = (v : E)
    rw [← map_neg, ← hw, hleft]
  right_inv x := by
    apply Subtype.ext
    have hx : (x : F) + C (R (B x)) = 0 := x.property
    change C (-R (B x)) = (x : F)
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hx).symm
  map_add' x y := Subtype.ext (map_add C (x : E) (y : E))
  map_smul' a x := Subtype.ext (map_smul C a (x : E))

theorem pole_multiplicity :
    Module.finrank 𝕜 (LinearMap.ker (LinearMap.id - walk A B C)) =
      Module.finrank 𝕜 (LinearMap.ker (LinearMap.id + signal R B C)) :=
  (kernelEquiv A R B C hleft hright).finrank_eq

omit hright in
/-- Eliminating the internal state, with no assumption that either
closed-loop inverse exists. -/
theorem compressed_solution (insert : F →ₗ[𝕜] E)
    (hA : ∀ y, A (insert y) = 0) (hC : ∀ y, C (insert y) = y)
    (y : F) (w : E) (hw : w - walk A B C w = insert y) :
    C w + signal R B C (C w) = y := by
  change w - (A w - B (C w)) = insert y at hw
  have e : w - A w = insert y - B (C w) := by
    rw [← sub_add] at hw
    exact eq_sub_of_add_eq hw
  have hs := hleft w
  have hf := hleft (insert y)
  rw [hA, sub_zero] at hf
  rw [e, map_sub, hf] at hs
  have hc := congrArg C hs
  rw [map_sub, hC] at hc
  change C w + C (R (B (C w))) = y
  exact eq_sub_iff_add_eq.mp hc.symm

omit hright in
/-- C (I-zW)⁻¹ C* = (I+M(z))⁻¹ at every regular argument.
Only the indicated one-sided inverse relations are used. -/
theorem compressed_resolvent (insert : F →ₗ[𝕜] E)
    (hA : ∀ y, A (insert y) = 0) (hC : ∀ y, C (insert y) = y)
    (Q : E →ₗ[𝕜] E) (hQ : ∀ x, Q x - walk A B C (Q x) = x)
    (P : F →ₗ[𝕜] F) (hP : ∀ y, P (y + signal R B C y) = y) (y : F) :
    C (Q (insert y)) = P y := by
  have e := compressed_solution A R B C hleft insert hA hC y _ (hQ (insert y))
  have ep := hP (C (Q (insert y)))
  rw [e] at ep
  exact ep.symm

omit hright in
/-- The Cayley compression identity before multiplication by i. -/
theorem compressed_cayley (insert : F →ₗ[𝕜] E)
    (hA : ∀ y, A (insert y) = 0) (hC : ∀ y, C (insert y) = y)
    (Q : E →ₗ[𝕜] E) (hQ : ∀ x, Q x - walk A B C (Q x) = x)
    (P : F →ₗ[𝕜] F) (hP : ∀ y, P (y + signal R B C y) = y) (y : F) :
    C (Q (insert y) + walk A B C (Q (insert y))) = P y - signal R B C (P y) := by
  have er := compressed_resolvent A R B C hleft insert hA hC Q hQ P hP y
  have es := compressed_solution A R B C hleft insert hA hC y _ (hQ (insert y))
  rw [er] at es
  have eq := congrArg C (hQ (insert y))
  rw [map_sub, hC, er] at eq
  have hboth := eq.trans es.symm
  rw [sub_eq_add_neg] at hboth
  have hneg := add_left_cancel hboth
  rw [map_add, er, ← hneg, sub_neg_eq_add]

omit hleft hright in
/-- At any complex phase (or any scalar over the ground field), the kernel
multiplicities coincide with no inverse hypothesis on the open system. -/
theorem nilpotent_pole_multiplicity (m : ℕ) (h : A ^ m = 0) (z : 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (LinearMap.id - walk (z • A) (z • B) C)) =
      Module.finrank 𝕜
        (LinearMap.ker (LinearMap.id + signal (openInv (z • A) m) (z • B) C)) := by
  have hz : (z • A) ^ m = 0 := by rw [smul_pow, h, smul_zero]
  exact pole_multiplicity _ _ _ _ (openInv_left _ m hz) (openInv_right _ m hz)

end
end FourierLowerBound.V2.Cut
