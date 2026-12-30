import FAV24HybridRowLocal2039

namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r}

namespace SpecialClassData2039
variable (C : SpecialClassData2039 D H)
variable {g : Fin a} {ell : ℕ} {I : Type*}
variable (P : HybridPlacement2039 (ell:=ell) (I:=I) (C.hybridEval (c:=c)) (C.hybridDest (c:=c)) g)
variable (V : HybridPivotData2039 P D.owner C.group)

theorem rowDataPivot (read : ∀u,V.pivot u=C.hybridPivot u)
    (own prev : Fin a) (hn:D.next own=prev) (s:Fin ell) (x:P.Rows D.owner own s) :
    D.mark own (C.rowData P V own prev hn s x).1.pivot=V.rowPivot own s x := by
  rcases x with x|x
  · exact D.markPositionAt x.2.1
  · rcases x with ⟨u,hu⟩
    rcases u with p|p
    · exact (C.normalRowPivot p own prev g hu.1 hn hu.2.1).trans (read (.inl p)).symm
    · exact (C.specialRowPivot p own prev g hu.1 hu.2.1).trans (read (.inr p)).symm

theorem rowDataSameEval (own prev : Fin a) (hn:D.next own=prev) (s:Fin ell)
    (x y:P.Rows D.owner own s) (he:V.rowEval own s x=V.rowEval own s y) :
    (C.rowData P V own prev hn s x).1.compatible (C.rowData P V own prev hn s y).1.pivot := by
  rcases x with x|x
  · trivial
  · rcases x with ⟨u,hu⟩
    rcases u with p|p
    · rcases y with y|y
      · exact C.normalOrdinaryCompat p (P.placed y.val) own prev g hu.1 y.2.1 hn hu.2.1 he
      · rcases y with ⟨w,hw⟩
        rcases w with q|q
        · exact C.normalNormalCompat p q own prev g hu.1 hw.1 hn hu.2.1 hw.2.1 he
        · have hnormal : C.normal p.val.1=true := p.2
          have hspecial := C.disjoint (D.u q.val) (C.deletedRead q.val q.2).2.1
          change p.val.1=D.u q.val at he
          rw [he,hspecial] at hnormal
          contradiction
    · trivial

theorem rowDataKernelGroup (own prev : Fin a) (hn:D.next own=prev) (s:Fin ell)
    (x:P.Rows D.owner own s) (e:Fin (b-D.M prev)⊕Fin (D.d own)≃Fin (D.M own)) j mask
    (eq:(C.rowData P V own prev hn s x).1=.kernel e j mask)
    (u:Fin (D.M own)) (hm:mask u=true) :
    C.group (D.mark own u)=C.group (V.rowEval own s x) := by
  rcases x with x|x
  · change SlotRecipe2039.single (D.positionAt x.2.1)=.kernel e j mask at eq
    cases eq
  · rcases x with ⟨q,hq⟩
    rcases q with p|p
    · exact C.normalKernelGroup p own prev g hq.1 hn hq.2.1 e j mask eq u hm
    · change SlotRecipe2039.single (D.positionAt (p.val.2.trans hq.1))=.kernel e j mask at eq
      cases eq

theorem rowDataKernelReserved (own prev : Fin a) (hn:D.next own=prev) (s:Fin ell)
    (x:P.Rows D.owner own s) (e:Fin (b-D.M prev)⊕Fin (D.d own)≃Fin (D.M own)) j mask
    (eq:(C.rowData P V own prev hn s x).1=.kernel e j mask) :
    ∃v:I,P.reserved v=true ∧ P.placed v=V.rowEval own s x ∧ P.seat v=s := by
  rcases x with x|x
  · change SlotRecipe2039.single (D.positionAt x.2.1)=.kernel e j mask at eq
    cases eq
  · exact x.2.2.2

#print axioms rowDataPivot
#print axioms rowDataSameEval
#print axioms rowDataKernelGroup
#print axioms rowDataKernelReserved
end SpecialClassData2039
end
end RectangularH3.FA2039S
