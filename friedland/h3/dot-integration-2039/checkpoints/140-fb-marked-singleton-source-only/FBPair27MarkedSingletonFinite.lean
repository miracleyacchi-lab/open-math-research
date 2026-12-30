import FBMarkedSourceUniformActual
import FBAugmentedReindex

/- Concrete original a=27 marked width4 sender to unmarked singleton:
   g=3/4 (pair10/11). Five actual groups per nonmarked source color,
   sizes (6,5,5,5,5), giving 26 ordinary labels and exactly 21 true
   tail coordinate differences. No fixed rank computation. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K:Type*} [Field K]

abbrev Pair27Group (j:Fin 5):=Fin (if j=0 then 5 else 4)

theorem pair27_tail_card:Fintype.card (VarGroupTail Pair27Group)=21:=by decide +kernel
theorem pair27_row_card:Fintype.card (ColoredGroupRow (C:=Fin 3) Pair27Group)=78:=by decide +kernel

/-- The selected actual source ordinary labels and pure coordinate receiver
    radials produce the ambient local interpolation at exactly the
    physical source shape of pair10/11. The free coordinate order is
    (tail index, nonmarked B color), equivalent to the old flatten. -/
theorem pair27_marked_singleton_actual {g:Nat} (hg:g≤4) :
    ∃ X:Fin 78→Fin 27→K,∃ Y:Fin 78→Fin 4→K,∃ rad:Fin (27-g)→Fin 27,
    ∃ lab:MarkedLocalDirections (Fin 3) (Fin 5) (Fin g)↪Fin 78,
      Function.Injective rad ∧
      ∀ T:Matrix (Fin 78) (Fin 27) K,
        ∃ U:Matrix (Fin 21×Fin 3) (Fin 27) K,
        ∃ V:Matrix (Fin 78) (Fin (27-g)) K,
        ∃ l:MarkedLocalDirections (Fin 3) (Fin 5) (Fin g)→K,
          (fun (o:Fin 78) (tc:Fin 21×Fin 3)=>X o ⟨tc.1.val+6,by omega⟩*Y o ⟨tc.2.val+1,by omega⟩)*U+
          V*(fun (p:Fin (27-g)) (a:Fin 27)=>if a=rad p then 1 else 0)+
          (∑j,l j•(fun (o:Fin 78) (a:Fin 27)=>if o=lab j then X (lab j) a else 0))=T := by
  classical
  let eTail:VarGroupTail Pair27Group≃Fin 21:=Fintype.equivOfCardEq (pair27_tail_card.trans (Fintype.card_fin _).symm)
  let tail:VarGroupTail Pair27Group↪Fin 27:=eTail.toEmbedding.trans
    ⟨fun t=>⟨t.val+6,by omega⟩,by intro i j eq;apply Fin.ext;have z:=congrArg Fin.val eq;omega⟩
  let sel:Fin g↪Fin 27:=Fin.castLEEmb (by omega)
  have disj:∀t e,tail t≠sel e:=by
    intro t e h
    have z:=congrArg Fin.val h
    change (eTail t).val+6=e.val at z
    omega
  let slot (j:Fin 5):Fin g↪Pair27Group j⊕Unit:=
    (Fin.castLEEmb (by change g≤(if j=0 then 5 else 4);split <;> omega)).trans
      ⟨Sum.inl,Sum.inl_injective⟩
  let eO:Fin 78≃ColoredGroupRow (C:=Fin 3) Pair27Group:=Fintype.equivOfCardEq ((Fintype.card_fin _).trans pair27_row_card.symm)
  let eF:Fin 21×Fin 3≃ColoredFreeCell (C:=Fin 3) Pair27Group:=eTail.symm.prodCongr (Equiv.refl _)
  letI:Fintype (Unselected sel):=Fintype.ofFinite _
  have cRad:Fintype.card (Unselected sel)=27-g:=by
    have h:=Fintype.card_congr (receiverCoordEquiv sel)
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let eP:Fin (27-g)≃Unselected sel:=Fintype.equivOfCardEq ((Fintype.card_fin _).trans cRad.symm)
  let lab:MarkedLocalDirections (Fin 3) (Fin 5) (Fin g)↪Fin 78:=(coloredSelectedLabel Pair27Group slot).trans eO.symm.toEmbedding
  let X0:=markedUniformSourceX (K:=K) (C:=Fin 3) Pair27Group tail sel slot
  let X:Fin 78→Fin 27→K:=fun o=>X0 (eO o)
  let Y:Fin 78→Fin 4→K:=fun o b=>if b.val=(eO o).1.val+1 then 1 else 0
  let rad:Fin (27-g)→Fin 27:=fun p=>(eP p).val
  have radInj:Function.Injective rad:=fun i j h=>eP.injective (Subtype.ext h)
  refine ⟨X,Y,rad,lab,radInj,?_⟩
  let A0:=coloredGroupA (K:=K) (C:=Fin 3) Pair27Group
  let Rb:Matrix (Unselected sel) (Fin 27) K:=(receiverRadial sel).transpose
  let C0:MarkedLocalDirections (Fin 3) (Fin 5) (Fin g)→Matrix (ColoredGroupRow (C:=Fin 3) Pair27Group) (Fin 27) K:=
      fun j=>outer (markedUniformV Pair27Group slot j) (markedUniformW Pair27Group tail sel slot j)
  have onto:=augmented_reindex_actual eO eF eP (Equiv.refl (Fin 27)) (Equiv.refl _) A0 Rb C0
      (markedUniform_augmented (K:=K) (C:=Fin 3) Pair27Group tail sel disj slot)
  have aRead:A0.submatrix eO eF=(fun (o:Fin 78) (tc:Fin 21×Fin 3)=>
       X o ⟨tc.1.val+6,by omega⟩*Y o ⟨tc.2.val+1,by omega⟩) := by
    ext o tc
    have h:=congrFun (congrFun (markedUniformFree_read (K:=K) (C:=Fin 3) Pair27Group tail sel slot) (eO o)) (eF tc)
    have htail:tail (eTail.symm tc.1)=⟨tc.1.val+6,by omega⟩:=by simp [tail]
    change coloredGroupA Pair27Group (eO o) (eF tc)=_
    rw [←h]
    change X0 (eO o) (tail (eTail.symm tc.1))*(if (eO o).1=tc.2 then 1 else 0)=_
    rw [htail]
    by_cases he:(eO o).1=tc.2
    · simp [X,Y,he]
    · have ne:tc.2.val+1≠(eO o).1.val+1:=by intro h0;apply he;apply Fin.ext;omega
      simp [X,Y,he,ne]
  have bRead:Rb.submatrix eP (Equiv.refl (Fin 27))=(fun p a=>if a=rad p then 1 else 0):=rfl
  have cRead (j:MarkedLocalDirections (Fin 3) (Fin 5) (Fin g)):
      (C0 j).submatrix eO (Equiv.refl (Fin 27))=(fun o a=>if o=lab j then X (lab j) a else 0) := by
    ext o a
    have ho:eO (lab j)=coloredSelectedLabel Pair27Group slot j:=by simp [lab]
    by_cases h:o=lab j
    · subst o
      simp [C0,outer,markedUniformV,markedUniformW,X,ho]
    · have ne:eO o≠coloredSelectedLabel Pair27Group slot j:=fun eq=>h (eO.injective (eq.trans ho.symm))
      simp [C0,outer,markedUniformV,markedUniformW,X,h,ne]
  rw [aRead,bRead] at onto
  simp_rw [Equiv.refl_apply,cRead] at onto
  exact onto

#print axioms pair27_tail_card
#print axioms pair27_row_card
#print axioms pair27_marked_singleton_actual
end
end RectangularH3.FBOriginalV24
