import FAR5PhysicalRadialArmRows2039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r n0 W0 out e : ℕ}
variable (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K)

/-- Original M.2 coordinate restriction: every excluded physical cell
has its own actual coordinate product mark. Active rows and selected
cells retain their literal original labels. Second trial is the same
statement with out=0 and all cells active. -/
structure RestrictedRadialChart where
  cellSplit : Fin W0⊕Fin out≃Cell a b
  activeMark : Fin n0↪Fin r
  coordinateMark : Fin out↪Fin r
  coordinateX : ∀j i,X (coordinateMark j) i=if i=(cellSplit (.inr j)).2 then 1 else 0
  coordinateY : ∀j i,Y (coordinateMark j) i=if i=(cellSplit (.inr j)).1 then 1 else 0
  pivotFree : Fin n0⊕Fin e≃Fin W0
  inverse : Matrix (Fin n0) (Fin n0) K
  inverseEq : inverse*pivotBlock
    ((radialRows X Y).submatrix activeMark (fun i=>cellSplit (.inl i))) pivotFree=1

namespace RestrictedRadialChart
variable {X Y} (C : RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=e) X Y)

def activeRows : Matrix (Fin n0) (Fin W0) K :=
  (radialRows X Y).submatrix C.activeMark (fun i=>C.cellSplit (.inl i))
def W : Matrix (Fin W0) (Fin e) K := kernelChart C.activeRows C.pivotFree C.inverse
def F : Matrix (Cell a b) (Fin e) K := fun n j=>Sum.elim (fun i=>C.W i j) (fun _=>0) (C.cellSplit.symm n)

/-- The old M.2 exterior coordinate products force their literal
excluded cell coefficients to zero. No dense radial annihilator rank
test in all ab coordinates is necessary. -/
theorem outsideZero (f : Cell a b→K) (rad:(radialRows X Y).mulVec f=0) (j:Fin out) :
    f (C.cellSplit (.inr j))=0 := by
  classical
  have h:=congrFun rad (C.coordinateMark j)
  change (∑n:Cell a b,X (C.coordinateMark j) n.2*Y (C.coordinateMark j) n.1*f n)=0 at h
  rw [Finset.sum_eq_single (C.cellSplit (.inr j))] at h
  · simpa [C.coordinateX,C.coordinateY] using h
  · intro n _ ne
    have he : n.2≠(C.cellSplit (.inr j)).2 ∨ n.1≠(C.cellSplit (.inr j)).1 := by
      by_contra h'
      push_neg at h'
      exact ne (Prod.ext h'.2 h'.1)
    rcases he with he|he
    · rw [C.coordinateX,if_neg he,zero_mul,zero_mul]
    · rw [C.coordinateY,if_neg he,mul_zero,zero_mul]
  · simp

theorem activeZero (f : Cell a b→K) (rad:(radialRows X Y).mulVec f=0) :
    C.activeRows.mulVec (fun i=>f (C.cellSplit (.inl i)))=0 := by
  classical
  funext i
  have h:=congrFun rad (C.activeMark i)
  have he:=Equiv.sum_comp C.cellSplit
    (fun n:Cell a b=>radialRows X Y (C.activeMark i) n * f n)
  rw [Fintype.sum_sum_type] at he
  have hz : (∑j:Fin out,radialRows X Y (C.activeMark i) (C.cellSplit (.inr j))*f (C.cellSplit (.inr j)))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [C.outsideZero f rad j,mul_zero]
  rw [hz,add_zero] at he
  exact he.trans h

/-- Any true radial-annihilated form belongs to the actual W0 chart
extended by literal zero outside the selected diagonal cells. -/
theorem cover (f : Cell a b→K) (rad:(radialRows X Y).mulVec f=0) :
    ∃w:Fin e→K,C.F.mulVec w=f := by
  classical
  let v : Fin W0→K := fun i=>f (C.cellSplit (.inl i))
  let w : Fin e→K := fun j=>v (C.pivotFree (.inr j))
  have hw : C.W.mulVec w=v := kernelChart_cover C.activeRows C.pivotFree C.inverse C.inverseEq v (C.activeZero f rad)
  refine ⟨w,?_⟩
  funext n
  cases h:C.cellSplit.symm n with
  | inl i =>
    have he : C.cellSplit (.inl i)=n := by rw [←h,Equiv.apply_symm_apply]
    have hz:=congrFun hw i
    change (∑j:Fin e,C.F n j*w j)=f n
    simp only [F,h,Sum.elim_inl]
    exact hz.trans (congrArg f he)
  | inr i =>
    have he : C.cellSplit (.inr i)=n := by rw [←h,Equiv.apply_symm_apply]
    change (∑j:Fin e,C.F n j*w j)=f n
    simp [F,h,←he,C.outsideZero f rad i]

#print axioms outsideZero
#print axioms activeZero
#print axioms cover
end RestrictedRadialChart
end
end FACombo.R5
