import FAV24SpecialClassRates2039
import FAV24RetainedBaselineWitnessV22039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
namespace SpecialClassData2039
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)

abbrev Retained := {q:D.Pair//C.deleted q=false}
def retainedL : C.Retained→Fin r := D.l∘Subtype.val
def retainedU : C.Retained→Fin r := D.u∘Subtype.val

def ownerPair (i:Fin a) (x y:Fin (D.M i)) : D.Pair :=
  ⟨(D.mark i x,D.mark i y),by rw [D.owner_mark,D.owner_mark]⟩
def keep (i:Fin a) (x y:Fin (D.M i)) : Bool := !C.deleted (C.ownerPair i x y)

def fixedMarks (i:Fin a) : Fin (D.M (D.next i))⊕Fin (D.M i)↪Fin r := by
  refine ⟨Sum.elim (D.mark (D.next i)) (D.mark i),?_⟩
  intro x y eq
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective eq)).2)
  · exact False.elim (D.noFix i (Sigma.mk.inj_iff.mp (D.labels.injective eq)).1)
  · exact False.elim (D.noFix i (Sigma.mk.inj_iff.mp (D.labels.injective eq)).1.symm)
  · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective eq)).2)

/-- The exact baseline-room arithmetic, not the full receiver packing.
Only genuine retained predecessor directions are counted. A missing
K-subset pair costs one distinct outside radial. This permits actual
unused outside labels and special groups of any class sizes. -/
structure RetainedRoom where
  ownBound : ∀i,D.M i≤b
  fixedBound : ∀i,D.M (D.next i)+D.M i≤c
  cover : ∀i,b-D.M (D.next i)≤D.M i
  enough : ∀i,D.M (D.next i)+D.M i+
    (∑j:Fin (D.M i),((b-D.M (D.next i))-Fintype.card {x:Fin (D.M i)//C.keep i x j=true}))+
    (c-(D.M (D.next i)+D.M i))*(b-D.M (D.next i))≤r

/-- Actual retained rectangular baseline receiver fills, from the
literal arithmetic above. The retained pair type omits every single
true deleted pair prior to the choice of any minor. -/
theorem retainedReceiverFill (B : C.RetainedRoom (c:=c)) (i : Fin a) :
    ∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039 (actualBaseline2039 D.owner D.next C.retainedL C.retainedU Y Z)
        (actualBaselineTag2039 D.owner D.next C.retainedL) (D.next i)).mulVec := by
  apply retainedBaselineReceiverWitness2039 D.owner D.next C.retainedL C.retainedU (D.next i)
    (C.fixedMarks i) (fun z=>D.owner_mark (D.next i) z) (C.keep i)
  · intro x y h
    have eq : C.deleted (C.ownerPair i x y)=false := by
      change (!C.deleted (C.ownerPair i x y))=true at h
      cases he:C.deleted (C.ownerPair i x y) <;> simp_all
    let q : C.Retained := ⟨C.ownerPair i x y,eq⟩
    refine ⟨q,rfl,rfl,?_⟩
    change D.next (D.owner (D.mark i x))=D.next i
    rw [D.owner_mark]
  · exact B.ownBound (D.next i)
  · exact B.ownBound i
  · exact B.cover i
  · exact B.fixedBound i
  · exact B.enough i

#print axioms retainedReceiverFill
end
end SpecialClassData2039
end RectangularH3.FA2039S
