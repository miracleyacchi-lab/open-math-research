import PaperActualJointFlag90
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped BigOperators Matrix
variable {K I C E J L : Type} [Field K] [Fintype C]
  [Fintype L] [DecidableEq L]
variable {P : C → Type} [∀ c, Fintype (P c)] [∀ c, DecidableEq (P c)]

noncomputable def splitPhysicalPivot91 {A B : Type} (p : A ↪ B) :
    A ⊕ {j : B // j ∉ Set.range p} ≃ B := by
  classical
  exact ((Equiv.ofInjective p p.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range p))

@[simp] theorem split_physical_inl91 {A B : Type} (p : A ↪ B) (i : A) :
    splitPhysicalPivot91 p (.inl i) = p i := by
  classical
  change Equiv.Set.sumCompl (Set.range p) (.inl (Equiv.ofInjective p p.injective i)) = _
  rw [Equiv.Set.sumCompl_apply_inl]
  rfl

@[simp] theorem split_physical_inr91 {A B : Type} (p : A ↪ B)
    (j : {j : B // j ∉ Set.range p}) :
    splitPhysicalPivot91 p (.inr j) = j.val := by
  classical
  exact Equiv.Set.sumCompl_apply_inr (Set.range p) j

/-- A simultaneous system has a nonzero chart denominator at the same
point at which the genuine cell pivots and support output pivot were chosen. -/
theorem physical_chart_guard91
    (W : ∀ c, Matrix (P c) E (MvPolynomial I K)) (p : ∀ c, P c ↪ E)
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) (x : I → K)
    (hp : ∀ c, (((W c).map (aeval x)).submatrix id (p c)).det ≠ 0)
    (he : ((M.map (aeval x)).submatrix e id).det ≠ 0) :
    aeval x (jointFlagDen90 (fun c => (W c).submatrix id (p c)) M e) ≠ 0 := by
  rw [jointFlagDen90,map_mul,jointDen81,map_prod]
  apply mul_ne_zero
  · change ((aeval x).toRingHom) (M.submatrix e id).det ≠ 0
    rw [RingHom.map_det]
    exact he
  · apply Finset.prod_ne_zero_iff.mpr
    intro c _
    change ((aeval x).toRingHom) ((W c).submatrix id (p c)).det ≠ 0
    rw [RingHom.map_det]
    exact hp c

#print axioms physical_chart_guard91
end RectangularH3.Paper
