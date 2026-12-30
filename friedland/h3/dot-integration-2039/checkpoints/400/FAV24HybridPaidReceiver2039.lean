import FAV24HybridRecipeCompatibility2039
import FAV24HybridReceiverPlan2039
import FAV24PaidReceiverPlanV82039

open scoped BigOperators
namespace RectangularH3.FA2039S
open RectangularH3
noncomputable section
variable {a b c r : ℕ} {Q P H S U I : Type*}
  [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
  [Fintype U] [Fintype I]

/-- The exact finite hybrid paid-seat data. As in the ordinary producer,
all dimensions/prefixes and row enumeration will be *derived* from the
actual placed marks plus correction labels. The row recipe fields are
literal normal cofactor / special directed-pair identities. -/
structure HybridPaidReceiver2039 (D : OwnerSystem2039 a b r)
    (C : PhysicalChart2039 a b c r Q P H) (destS : S→Fin a) (sl su : S→Fin r)
    (eval : U→Fin r) (dest : U→Fin a) (g : Fin a) where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b
  placement : HybridPlacement2039 (ell:=c-(D.M g+D.M (seq 0).val)) (I:=I) eval dest g
  outside : ∀x:I,D.owner (placement.placed x)≠g ∧ D.owner (placement.placed x)≠(seq 0).val
  mass : ∀s,(∑x:placement.SeatMarks s,placement.weight x.val)=b-D.M g
  pivots : HybridPivotData2039 placement D.owner C.group
  recipe : ∀i:Fin t,∀s,placement.Rows D.owner (seq i.succ).val s→
      SlotRecipe2039 (D.M (seq i.succ).val) (b-D.M (seq i.castSucc).val) (D.d (seq i.succ).val)
  pivotRead : ∀i s x,D.mark (seq i.succ).val (recipe i s x).pivot=pivots.rowPivot _ s x
  sameEval : ∀i s x y,pivots.rowEval (seq i.succ).val s x=pivots.rowEval (seq i.succ).val s y→
      (recipe i s x).compatible (recipe i s y).pivot
  kernelGroup : ∀i s x (e:Fin (b-D.M (seq i.castSucc).val)⊕Fin (D.d (seq i.succ).val)≃Fin (D.M (seq i.succ).val)) j mask,
      recipe i s x=.kernel e j mask→∀v,mask v=true→
      C.group (D.mark (seq i.succ).val v)=C.group (pivots.rowEval _ s x)
  kernelReserved : ∀i s x (e:Fin (b-D.M (seq i.castSucc).val)⊕Fin (D.d (seq i.succ).val)≃Fin (D.M (seq i.succ).val)) j mask,
      recipe i s x=.kernel e j mask→∃v:I,placement.reserved v=true ∧
      placement.placed v=pivots.rowEval _ s x ∧ placement.seat v=s
  ownerOwn : ∀i,C.owner (D.mark g i)=g
  predecessorPairs : ∀i j:Fin (D.M (seq 0).val),∃q:Q,
      C.l q=D.mark (seq 0).val i ∧ C.u q=D.mark (seq 0).val j ∧ C.next (C.owner (C.l q))=g
  actualRecipe : ∀i s x,HybridRowPlan2039 C destS sl su g (pivots.rowEval _ s x)
      (D.mark (seq i.succ).val) (D.mark (seq i.castSucc).val) (recipe i s x)

namespace HybridPaidReceiver2039
variable {D : OwnerSystem2039 a b r} {C : PhysicalChart2039 a b c r Q P H}
variable {destS : S→Fin a} {sl su : S→Fin r} {eval : U→Fin r} {dest : U→Fin a} {g : Fin a}
variable (A : HybridPaidReceiver2039 (I:=I) D C destS sl su eval dest g)

theorem fixedOutside (x : I) (j : Fin (D.M g+D.M (A.seq 0).val)) :
    A.placement.placed x≠fixedReceiverMarks2039 (fun i=>D.M (A.seq i).val)
      (D.receiverLabels g A.seq) j := by
  intro eq
  change A.placement.placed x=Sum.elim (fun v=>D.receiverLabelFn g A.seq (.inl v))
      (fun v=>D.receiverLabelFn g A.seq (.inr ⟨0,v⟩)) (finSumFinEquiv.symm j) at eq
  cases he : finSumFinEquiv.symm j with
  | inl v =>
    have e : A.placement.placed x=D.mark g v := by
      rw [he] at eq
      exact eq
    exact (A.outside x).1 ((congrArg D.owner e).trans (D.owner_mark g v))
  | inr v =>
    have e : A.placement.placed x=D.mark (A.seq 0).val v := by
      rw [he] at eq
      exact eq
    exact (A.outside x).2 ((congrArg D.owner e).trans (D.owner_mark _ _))

def n (i : Fin A.t) (s : Fin (c-(D.M g+D.M (A.seq 0).val))) : ℕ :=
  Fintype.card (A.placement.Rows D.owner (A.seq i.succ).val s)

def rowEnum (i : Fin A.t) (s : Fin (c-(D.M g+D.M (A.seq 0).val))) :
    Fin (A.n i s)≃A.placement.Rows D.owner (A.seq i.succ).val s :=
  (Fintype.equivFin _).symm

theorem exactMass (s : Fin (c-(D.M g+D.M (A.seq 0).val))) :
    ∑i,A.n i s=b-D.M g := by
  unfold n
  rw [A.placement.ownerRowsMass D.owner A.seq A.outside s,A.mass]

def toHybridPlan : HybridReceiverPlan2039 C destS sl su g I := by
  refine {
    ng := D.M g
    t := A.t
    m := fun i=>D.M (A.seq i).val
    labels := D.receiverLabels g A.seq
    placed := A.placement.placed
    fixedBound := A.fixedBound
    ngb := A.ngb
    outside := A.fixedOutside
    seat := A.placement.seat
    pref := seatPrefix2039 A.n
    count := A.n
    d := fun i=>D.d (A.seq i.succ).val
    rows := fun i s w=>A.recipe i s (A.rowEnum i s w)
    eval := fun i s w=>A.pivots.rowEval _ s (A.rowEnum i s w)
    evalSeat := fun i s w=>A.pivots.rowPlacedExists _ s (A.rowEnum i s w)
    pivotInj := ?_
    compatible := ?_
    countNext := fun i s=>seatPrefix_next2039 A.n i s
    init := seatPrefix_zero2039 A.n
    final := ?_
    cap := seatPrefix_cap2039 A.n A.exactMass
    sizes := A.sizes
    ownerOwn := A.ownerOwn
    predecessorPairs := A.predecessorPairs
    rowPlan := fun i s w=>A.actualRecipe i s (A.rowEnum i s w)
  }
  · intro i s w v eq
    apply (A.rowEnum i s).injective
    apply A.pivots.rowPivot_inj (A.seq i.succ).val s
    rw [←A.pivotRead i s,←A.pivotRead i s,eq]
  · intro i s w v
    exact A.pivots.rowCompatible (A.seq i.succ).val s (D.mark (A.seq i.succ).val)
      (A.recipe i s) (A.pivotRead i s) (A.sameEval i s) (A.kernelGroup i s)
      (A.kernelReserved i s) (A.rowEnum i s w) (A.rowEnum i s v)
  · intro s
    rw [seatPrefix_last2039,A.exactMass]

#print axioms fixedOutside
#print axioms exactMass
#print axioms toHybridPlan
end HybridPaidReceiver2039
end
end RectangularH3.FA2039S
