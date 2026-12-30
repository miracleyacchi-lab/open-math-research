import FAV24SpecialRetainedRoom2039
import FAV24SurjectiveMinor2039
import FAV24SpecialClassPacking2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
namespace SpecialClassData2039
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)

/-- Literal injection of retained baseline labels into the original
full baseline. No deleted pair appears in the image. -/
def retainedEmbedding : ActualBaselineCols2039 a b c r C.Retained↪ActualBaselineCols2039 a b c r D.Pair := by
  refine ⟨Sum.map id Subtype.val,?_⟩
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h))

theorem retainedExclude (q : (C.ordered c).S) : Sum.inr q.val∉Set.range C.retainedEmbedding := by
  rintro ⟨i,he⟩
  rcases i with i|i
  · cases he
  · have e : i.val=q.val := Sum.inr_injective he
    have h : C.deleted i.val=false := i.2
    rw [e,q.2] at h
    contradiction

theorem retainedEntry (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (i:TensorIndex a b c)
    (q:ActualBaselineCols2039 a b c r C.Retained) :
    actualBaseline2039 D.owner D.next C.retainedL C.retainedU Y Z i q=
      actualBaseline2039 D.owner D.next D.l D.u Y Z i (C.retainedEmbedding q) := by
  rcases q with q|q <;> rfl

theorem retainedTag (q:ActualBaselineCols2039 a b c r C.Retained) :
    actualBaselineTag2039 D.owner D.next C.retainedL q=
      actualBaselineTag2039 D.owner D.next D.l (C.retainedEmbedding q) := by
  rcases q with q|q <;> rfl

/-- Actual retained minor in the *full original* label set, obtained
from the true restricted receiver fill. Only the arithmetic room
condition remains; no determinant witness is supplied to this lemma. -/
theorem retainedMinorAt (B : C.RetainedRoom (c:=c)) (p : (C.ordered c).S) :
    ∃e:Fin b×Fin c↪ActualBaselineCols2039 a b c r D.Pair,
      (∀j,actualBaselineTag2039 D.owner D.next D.l (e j)=D.next (D.owner (D.l p.val))) ∧
      (∀q:(C.ordered c).S,Sum.inr q.val∉Set.range e) ∧
      ∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
        (deletedMinor2039 (trueReceiverRows2039 (actualBaseline2039 D.owner D.next D.l D.u Y Z)
          (D.next (D.owner (D.l p.val)))) e).det≠0 := by
  classical
  let i:=D.owner (D.l p.val)
  obtain ⟨Y,Z,h⟩ := C.retainedReceiverFill B i
  obtain ⟨e,tag,nz⟩ := receiverActualMinor2039
    (actualBaseline2039 D.owner D.next C.retainedL C.retainedU Y Z)
    (actualBaselineTag2039 D.owner D.next C.retainedL) (D.next i) h
  let E := e.trans C.retainedEmbedding
  refine ⟨E,?_,?_,Y,Z,?_⟩
  · intro j
    change actualBaselineTag2039 D.owner D.next D.l (C.retainedEmbedding (e j))=D.next i
    rw [←C.retainedTag]
    exact tag j
  · intro q
    rintro ⟨j,he⟩
    exact C.retainedExclude (c:=c) q ⟨e j,he⟩
  · have eq : ((fun x j=>actualBaseline2039 D.owner D.next C.retainedL C.retainedU Y Z (D.next i,x) j :
        Matrix (Fin b×Fin c) (ActualBaselineCols2039 a b c r C.Retained) ℂ).submatrix id e)=
        deletedMinor2039 (trueReceiverRows2039 (actualBaseline2039 D.owner D.next D.l D.u Y Z) (D.next i)) E := by
      ext x j
      exact C.retainedEntry Y Z _ _
    exact eq ▸ nz

/-- All needed minors now follow from true room. Their individual
nonzero evaluations are allowed to differ; the polynomial common-open
step needs only that each actual determinant is nonzero somewhere. -/
def retainedMinors (B : C.RetainedRoom (c:=c)) : (C.ordered c).RetainedMinors := by
  classical
  choose e he using C.retainedMinorAt B
  exact ⟨e,fun p=>(he p).1,fun p=>(he p).2.1,fun p=>(he p).2.2⟩

/-- Full exact V24 special/normal class packing theorem from ONLY
finite true labels, exact retained-room arithmetic, and literal class
seat packing inequalities. All actual minor/rank/cofactor/receiver
conditions are created by the preceding proofs. -/
theorem grid_of_class_room_packings (B : C.RetainedRoom (c:=c)) (G : C.GroupLabels)
    (A : ∀g,C.ClassPacking (c:=c) G g) : GridSpan a b c r :=
  C.grid_of_class_packings (C.retainedMinors B) G A

#print axioms retainedMinorAt
#print axioms retainedMinors
#print axioms grid_of_class_room_packings
end
end SpecialClassData2039
end RectangularH3.FA2039S
