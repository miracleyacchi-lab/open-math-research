import FAV24HybridRowDataCompat2039
import FAV24HybridSpecialGrid2039

open RectangularH3
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)

namespace SpecialClassData2039
/-- Entire class-plan receiver input: only true placed marks, exact
whole-group reservation, genuine reverse path and literal integer
seat mass. No row recipes, pivots, local matrices, or rank premises. -/
structure PaidSeats (g : Fin a) (I : Type*) [Fintype I] where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  predecessor : D.next (seq 0).val=g
  nextOnPath : ∀i:Fin t,D.next (seq i.succ).val=(seq i.castSucc).val
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b
  P : HybridPlacement2039 (ell:=c-(D.M g+D.M (seq 0).val)) (I:=I) (C.hybridEval (c:=c)) (C.hybridDest (c:=c)) g
  outside : ∀x:I,D.owner (P.placed x)≠g ∧ D.owner (P.placed x)≠(seq 0).val
  mass : ∀s,(∑x:P.SeatMarks s,P.weight x.val)=b-D.M g
  one : ∀x y:I,P.reserved x=true→P.reserved y=true→C.group (P.placed x)=C.group (P.placed y)→P.seat x=P.seat y→x=y
  apart : ∀x y:I,P.reserved x=true→P.reserved y=false→C.group (P.placed x)≠C.group (P.placed y)

namespace PaidSeats
variable {C} {g : Fin a} {I : Type*} [Fintype I]
variable (A : C.PaidSeats (c:=c) g I)

def toPaid : HybridPaidReceiver2039 (I:=I) D (C.ordered c).chart ((C.ordered c).dest)
    (D.l∘(C.ordered c).pair) (D.u∘(C.ordered c).pair) C.hybridEval C.hybridDest g := by
  let V := C.hybridPivots A.P A.one A.apart
  refine {
    t := A.t
    seq := A.seq
    fixedBound := A.fixedBound
    ngb := A.ngb
    sizes := A.sizes
    placement := A.P
    outside := A.outside
    mass := A.mass
    pivots := V
    recipe := fun i s x=>(C.rowData A.P V (A.seq i.succ).val (A.seq i.castSucc).val (A.nextOnPath i) s x).1
    pivotRead := ?_
    sameEval := ?_
    kernelGroup := ?_
    kernelReserved := ?_
    ownerOwn := D.owner_mark g
    predecessorPairs := ?_
    actualRecipe := fun i s x=>(C.rowData A.P V (A.seq i.succ).val (A.seq i.castSucc).val (A.nextOnPath i) s x).2
  }
  · intro i s x
    exact C.rowDataPivot A.P V (fun _=>rfl) _ _ (A.nextOnPath i) s x
  · intro i s x y h
    exact C.rowDataSameEval A.P V _ _ (A.nextOnPath i) s x y h
  · intro i s x e j mask eq u hm
    exact C.rowDataKernelGroup A.P V _ _ (A.nextOnPath i) s x e j mask eq u hm
  · intro i s x e j mask eq
    exact C.rowDataKernelReserved A.P V _ _ (A.nextOnPath i) s x e j mask eq
  · intro i j
    let x:=D.mark (A.seq 0).val i
    let y:=D.mark (A.seq 0).val j
    let q : D.Pair := ⟨(x,y),by unfold x y; rw [D.owner_mark,D.owner_mark]⟩
    refine ⟨q,rfl,rfl,?_⟩
    change D.next (D.owner x)=g
    unfold x
    rw [D.owner_mark]
    exact A.predecessor
end PaidSeats

/-- The hybrid chart theorem from actual class labels, the selected true
retained-baseline minor and purely numerical class seat data. The full
B/W and one common actual chart are constructed by preceding theorems. -/
theorem grid_of_paid_classes (W : (C.ordered c).RetainedMinors)
    {I : Fin a→Type*} [∀g,Fintype (I g)]
    (A : ∀g,C.PaidSeats (c:=c) g (I g)) : GridSpan a b c r :=
  grid_of_hybrid_special_chart2039 (C.ordered c).chart ((C.ordered c).correctionChart W)
    (fun g=>(A g).toPaid.toHybridPlan)

#print axioms PaidSeats.toPaid
#print axioms grid_of_paid_classes
end SpecialClassData2039
end
end RectangularH3.FA2039S
