import FAV24HybridCorrectionLabels2039
import FAV24RestrictedNormalTransfer2039
import FAV24HybridPaidReceiver2039

namespace RectangularH3.FA2039S
open RectangularH3
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r}

/-- Actual position of any existing mark in its literal owner, with
only the genuine dependent Fin cast. -/
def OwnerSystem2039.positionAt (D : OwnerSystem2039 a b r) {u : Fin r} {i : Fin a}
    (h:D.owner u=i) : Fin (D.M i) := Fin.cast (congrArg D.M h) (D.ownerPos u)

theorem OwnerSystem2039.markPositionAt (D : OwnerSystem2039 a b r) {u : Fin r} {i : Fin a}
    (h:D.owner u=i) : D.mark i (D.positionAt h)=u := by
  subst i
  exact D.labels.apply_symm_apply u

namespace SpecialClassData2039
variable (C : SpecialClassData2039 D H)

abbrev RowRecipe (g own prev : Fin a) (ev : Fin r) :=
  Σ R:SlotRecipe2039 (D.M own) (b-D.M prev) (D.d own),
    HybridRowPlan2039 ((C.rates.restriction c).chart) ((C.ordered c).dest)
      (D.l∘(C.ordered c).pair) (D.u∘(C.ordered c).pair) g ev (D.mark own) (D.mark prev) R

/-- Actual original cofactor row in the refined normal chart, using the
same physical source/eval/successor labels and kernel recipe. -/
def normalSlot (p : C.rates.Normal) (own prev : Fin a) (ho:D.owner p.val.1=own)
    (hn:D.next own=prev) : SlotRecipe2039 (D.M own) (b-D.M prev) (D.d own) := by
  subst own prev
  exact D.recipe p.val

def normalRow (p : C.rates.Normal) (own prev g : Fin a) (ho:D.owner p.val.1=own)
    (hn:D.next own=prev) (hg:D.dest p.val=g) : C.RowRecipe (c:=c) g own prev p.val.1 :=
  ⟨C.normalSlot p own prev ho hn,by
    subst own prev g
    exact .old (.transfer ((D.transferPlan c p.val).restrictChart (C.rates.restriction c) p rfl))⟩

theorem normalRowPivot (p : C.rates.Normal) (own prev g : Fin a) (ho:D.owner p.val.1=own)
    (hn:D.next own=prev) (hg:D.dest p.val=g) :
    D.mark own (C.normalRow (c:=c) p own prev g ho hn hg).1.pivot=D.source p.val := by
  subst own prev
  change D.mark (D.owner p.val.1) (D.recipe p.val).pivot=D.source p.val
  unfold OwnerSystem2039.recipe transferRecipe2039
  split <;> change D.mark (D.owner p.val.1) (D.sourceEquiv p.val.1 (.inr p.val.2))=D.source p.val
  all_goals rw [D.sourceEquiv_selected] <;> rfl

/-- True directed special pair singleton, with actual source pivot
and actual earlier-class recipient. -/
def specialRow (p : (C.ordered c).S) (own prev g : Fin a) (ho:D.owner (D.u p.val)=own)
    (hg:(C.ordered c).dest p=g) : C.RowRecipe (c:=c) g own prev (D.u p.val) := by
  let j := D.positionAt (p.val.2.trans ho)
  exact ⟨.single j,.special p j rfl (D.markPositionAt (p.val.2.trans ho)).symm rfl hg⟩

theorem specialRowPivot (p : (C.ordered c).S) (own prev g : Fin a) (ho:D.owner (D.u p.val)=own)
    (hg:(C.ordered c).dest p=g) :
    D.mark own (C.specialRow p own prev g ho hg).1.pivot=D.l p.val :=
  D.markPositionAt (p.val.2.trans ho)

def ordinaryRow (u : Fin r) (own prev g : Fin a) (h:D.owner u=own) : C.RowRecipe (c:=c) g own prev u :=
  ⟨.single (D.positionAt h),.old (.ordinary (D.positionAt h) rfl (D.markPositionAt h))⟩

variable {g : Fin a} {ell : ℕ} {I : Type*}
variable (P : HybridPlacement2039 (ell:=ell) (I:=I) (C.hybridEval (c:=c)) (C.hybridDest (c:=c)) g)
variable (V : HybridPivotData2039 P D.owner C.group)

def rowData (own prev : Fin a) (hn:D.next own=prev) (s:Fin ell)
    (x:P.Rows D.owner own s) : C.RowRecipe (c:=c) g own prev (V.rowEval own s x) := by
  rcases x with x|x
  · exact C.ordinaryRow (P.placed x.val) own prev g x.2.1
  · rcases x with ⟨x,hx⟩
    rcases x with p|p
    · exact C.normalRow p own prev g hx.1 hn hx.2.1
    · exact C.specialRow p own prev g hx.1 hx.2.1

#print axioms OwnerSystem2039.markPositionAt
#print axioms normalRow
#print axioms normalRowPivot
#print axioms specialRow
#print axioms specialRowPivot
#print axioms ordinaryRow
#print axioms rowData
end SpecialClassData2039
end
end RectangularH3.FA2039S
