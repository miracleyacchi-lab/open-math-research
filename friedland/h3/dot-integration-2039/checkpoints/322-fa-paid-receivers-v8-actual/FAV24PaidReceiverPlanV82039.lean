import FAV24SymbolicSeatCompatibilityV72039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- This is the complete purely combinatorial placed-seat interface.
All row codes, prefix counts, and recipe pivot compatibility will be
derived, not provided. Native and signed outside-subset plans satisfy
the same exact gate. -/
structure PaidReceiverPlan (c : ℕ) (g : Fin a) (I : Type*) [Fintype I] where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  predecessor : D.next (seq 0).val=g
  nextOnPath : ∀i:Fin t,D.next (seq i.succ).val=(seq i.castSucc).val
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b
  U : D.PlacedReceiver g (c-(D.M g+D.M (seq 0).val)) I
  outside : ∀x:I,D.owner (U.placed x)≠g ∧
    D.owner (U.placed x)≠(seq 0).val
  mass : ∀s,(∑x:U.SeatMarks s,U.weight x.val)=b-D.M g

namespace PaidReceiverPlan
variable {D} {c : ℕ} {g : Fin a} {I : Type*} [Fintype I]
variable (A : D.PaidReceiverPlan c g I)

theorem fixedOutside (x : I)
    (j : Fin (D.M g+D.M (A.seq 0).val)) :
    A.U.placed x≠fixedReceiverMarks2039 (fun i=>D.M (A.seq i).val)
      (D.receiverLabels g A.seq) j := by
  intro eq
  change A.U.placed x=Sum.elim (fun v=>D.receiverLabelFn g A.seq (.inl v))
      (fun v=>D.receiverLabelFn g A.seq (.inr ⟨0,v⟩)) (finSumFinEquiv.symm j) at eq
  cases he : finSumFinEquiv.symm j with
  | inl v =>
    have e : A.U.placed x=D.mark g v := by
      rw [he] at eq
      exact eq
    exact (A.outside x).1 ((congrArg D.owner e).trans (D.owner_mark g v))
  | inr v =>
    have e : A.U.placed x=D.mark (A.seq 0).val v := by
      rw [he] at eq
      exact eq
    exact (A.outside x).2 ((congrArg D.owner e).trans (D.owner_mark _ _))

def n (i : Fin A.t) (s : Fin (c-(D.M g+D.M (A.seq 0).val))) : ℕ :=
  Fintype.card (A.U.Rows (A.seq i.succ).val s)

theorem exactMass (s : Fin (c-(D.M g+D.M (A.seq 0).val))) :
    ∑i,A.n i s=b-D.M g := by
  unfold n
  rw [A.U.ownerRowsMass A.seq A.outside s,A.mass]

def toSeatPlan : D.SeatPlan c g I := by
  refine {
    t := A.t
    seq := A.seq
    predecessor := A.predecessor
    nextOnPath := A.nextOnPath
    placed := A.U.placed
    fixedBound := A.fixedBound
    ngb := A.ngb
    outside := A.fixedOutside
    seat := A.U.seat
    pref := seatPrefix2039 A.n
    count := A.n
    codes := fun i s j=>A.U.rowCode (A.seq i.succ).val (A.seq i.castSucc).val
      (A.nextOnPath i) s (A.U.rowEnum (A.seq i.succ).val s j)
    evalSeat := ?_
    pivotInj := ?_
    compatible := ?_
    countNext := fun i s=>seatPrefix_next2039 A.n i s
    init := seatPrefix_zero2039 A.n
    final := ?_
    cap := seatPrefix_cap2039 A.n A.exactMass
    sizes := A.sizes
  }
  · intro i s j
    exact A.U.rowEvalSeat c _ _ (A.nextOnPath i) s (A.U.rowEnum _ s j)
  · intro i s
    exact (A.U.rowsCompatible c _ _ (A.nextOnPath i) s).1
  · intro i s
    exact (A.U.rowsCompatible c _ _ (A.nextOnPath i) s).2
  · intro s
    rw [seatPrefix_last2039,A.exactMass]

end PaidReceiverPlan

/-- Exact uniform normal packet theorem from actual paid placements.
There are no supplied geometric conditions or per-format rank tests. -/
theorem grid_of_paid_receivers (c : ℕ) {I : Fin a → Type*} [∀g,Fintype (I g)]
    (plans : ∀g,D.PaidReceiverPlan c g (I g)) : GridSpan a b c r :=
  D.grid_of_symbolic_seats c (fun g=>(plans g).toSeatPlan)

end
end OwnerSystem2039
#print axioms OwnerSystem2039.PaidReceiverPlan.toSeatPlan
#print axioms OwnerSystem2039.grid_of_paid_receivers
end RectangularH3.FA2039S
