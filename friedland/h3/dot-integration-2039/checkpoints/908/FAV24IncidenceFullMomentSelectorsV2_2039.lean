import FAV24IncidenceDetWitnessCoordV3_2039
open RectangularH3
namespace RectangularH3.FA2039S
noncomputable section
variable {a b r:Nat} (P:IncPlan a b r)

theorem incFullMomentSelectors (i:Fin a) (hf:P.f i<b)
 (hM:∀g:IncDFull P i,P.M g.val<b)
 (hpart:Fintype.card (Σg:IncDFull P i,Fin (b-P.M g.val-1))=P.f i) :
 ∃sel:∀g:IncDFull P i,Fin (b-P.M g.val)↪Fin b,
   (∀g j,(sel g j).val≤P.f i) ∧
   (∀g,∃j,(sel g j).val=0) ∧
   (∀t:Fin (P.f i),∃g:IncDFull P i,∃j,(sel g j).val=t.val+1) := by
 classical
 let E:Fin (P.f i)≃(Σg:IncDFull P i,Fin (b-P.M g.val-1)):=
   Fintype.equivOfCardEq (by rw [Fintype.card_fin];exact hpart.symm)
 let raw(g:IncDFull P i):Unit⊕Fin (b-P.M g.val-1)→Fin b :=
   Sum.elim (fun _=>⟨0,by omega⟩) (fun j=>⟨(E.symm ⟨g,j⟩).val+1,by
      have ht:=(E.symm ⟨g,j⟩).isLt;omega⟩)
 have rinj(g:IncDFull P i):Function.Injective (raw g):=by
   intro x y he
   have h:=congrArg Fin.val he
   rcases x with x|x <;> rcases y with y|y
   · cases x;cases y;rfl
   · change 0=(E.symm ⟨g,y⟩).val+1 at h
     omega
   · change (E.symm ⟨g,x⟩).val+1=0 at h
     omega
   · change (E.symm ⟨g,x⟩).val+1=(E.symm ⟨g,y⟩).val+1 at h
     have hxy:=E.symm.injective (Fin.ext (by omega : (E.symm ⟨g,x⟩).val=(E.symm ⟨g,y⟩).val))
     exact congrArg Sum.inr (Fin.ext (congrArg
       (fun z:Σg:IncDFull P i,Fin (b-P.M g.val-1)=>z.2.val) hxy))
 let C (g:IncDFull P i):Fin (b-P.M g.val)≃Unit⊕Fin (b-P.M g.val-1):=
   Fintype.equivOfCardEq (by
     have hg:=hM g
     simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
     omega)
 let sel (g:IncDFull P i):Fin (b-P.M g.val)↪Fin b:=
   (C g).toEmbedding.trans ⟨raw g,rinj g⟩
 refine ⟨sel,?_,?_,?_⟩
 · intro g j
   change (raw g (C g j)).val≤P.f i
   rcases C g j with uu|j
   · exact Nat.zero_le _
   · exact Nat.succ_le_of_lt (E.symm ⟨g,j⟩).isLt
 · intro g
   refine ⟨(C g).symm (.inl ()),?_⟩
   change (raw g (C g ((C g).symm (.inl ())))).val=0
   rw [Equiv.apply_symm_apply]
   rfl
 · intro t
   let z:=E t
   refine ⟨z.1,(C z.1).symm (.inr z.2),?_⟩
   change (raw z.1 (C z.1 ((C z.1).symm (.inr z.2)))).val=t.val+1
   rw [Equiv.apply_symm_apply]
   change (E.symm (E t)).val+1=t.val+1
   rw [E.symm_apply_apply]

#print axioms incFullMomentSelectors
end
end RectangularH3.FA2039S
