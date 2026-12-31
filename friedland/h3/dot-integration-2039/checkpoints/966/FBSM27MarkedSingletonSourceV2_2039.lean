import FBSameMarked27LayoutV2_2039
import FBSameMarkedActualMatrixV3_2039
import FBSMGroupedCoordinateTarget2039

namespace RectangularH3.FBOriginalV24.SM27Singleton
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

local notation "L" => SM27.exactLayout

theorem base_four : ∀ g:Fin 15,4≤(SM27.base g).val:=by
  decide +kernel

def pick (g:Fin 15) (e:Fin 4):Fin 78:=⟨(SM27.base g).val-4+e.val,by
  have h:=base_four g
  have hb:=(SM27.base g).isLt
  have he:=e.isLt
  omega⟩

theorem pick_group : ∀ (g:Fin 15) (e:Fin 4),SM27.group (pick g e)=g:=by
  decide +kernel

theorem pick_nonbase (g:Fin 15) (e:Fin 4):pick g e≠SM27.base g:=by
  intro h
  have z:=congrArg Fin.val h
  change (SM27.base g).val-4+e.val=(SM27.base g).val at z
  have h0:=base_four g
  have he:=e.isLt
  omega

theorem pick_injective (g:Fin 15):Function.Injective (pick g):=by
  intro e f h
  apply Fin.ext
  have z:=congrArg Fin.val h
  change (SM27.base g).val-4+e.val=(SM27.base g).val-4+f.val at z
  omega

def sourceEval : SMVar 27 78 15→ℂ
  | .inl _=>0
  | .inr (l,i)=>if h:i.val<4 then
      if l=pick (SM27.group l) ⟨i.val,h⟩ then 1 else 0
    else smFreeEval L (.inr (l,i))

theorem source_tail_read (l:Fin 78) (i:Fin 27) (hi:¬i.val<4):
    sourceEval (.inr (l,i))=smFreeEval L (.inr (l,i)):=by
  simp only [sourceEval,dif_neg hi]

theorem source_free_eq :
    (smAfreePoly L).map (MvPolynomial.eval sourceEval)=
      (smAfreePoly L).map (MvPolynomial.eval (smFreeEval L)):=by
  ext u v
  change eval sourceEval (smX L ((SM27.exactLayout).freeLabel u) (smTailA L v.1)*
      smY L ((SM27.exactLayout).freeLabel u) (smOrdB v.2))=
    eval (smFreeEval L) (smX L ((SM27.exactLayout).freeLabel u) (smTailA L v.1)*
      smY L ((SM27.exactLayout).freeLabel u) (smOrdB v.2))
  simp only [map_mul,smX_free,MvPolynomial.eval_X]
  have hb:smOrdB v.2≠0:=by
    intro h
    have z:=congrArg Fin.val h
    change v.2.val+1=0 at z
    omega
  simp only [smY,smYg,if_neg hb,MvPolynomial.eval_C]
  have hi:¬(smTailA L v.1).val<4:=by
    change ¬6+v.1.val<4
    omega
  rw [source_tail_read _ _ hi]

theorem source_free_onto :
    Function.Surjective ((smAfreePoly L).map (MvPolynomial.eval sourceEval)).mulVec:=by
  rw [source_free_eq]
  exact smFreeSample_onto L

theorem source_pick_read (g:Fin 15) (e f:Fin 4):
    eval sourceEval (smX L (pick g e) ⟨f.val,by omega⟩)=
      if f=e then 1 else 0:=by
  have hnb:pick g e≠(SM27.exactLayout).base ((SM27.exactLayout).group (pick g e)):=by
    change pick g e≠SM27.base (SM27.group (pick g e))
    rw [pick_group]
    exact pick_nonbase g e
  rw [smX,if_neg hnb,MvPolynomial.eval_X]
  have hi:(⟨f.val,by omega⟩:Fin 27).val<4:=f.isLt
  simp only [sourceEval,dif_pos hi]
  change (if pick g e=pick (SM27.group (pick g e)) f then (1:ℂ) else 0)=_
  rw [pick_group]
  by_cases h:f=e
  · subst f
    simp
  · have hn:pick g e≠pick g f:=fun he=>h ((pick_injective g he).symm)
    simp [hn,h]

def receiverSel {q:Nat} (hq:q≤4):Fin q↪Fin 27:=
  Fin.castLEEmb (by omega)

def selectedLabel {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):Fin 78:=
  pick h.1 (Fin.castLEEmb hq h.2)

def selectedSeat {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):SMFree 27⊕Fin 15:=
  (smRowEquiv L).symm (selectedLabel hq h)

def selectedVel {q:Nat} (hq:q≤4) (h:Fin 15×Fin q) (i:Fin 27):ℂ:=
  eval sourceEval (smX L (selectedLabel hq h) i)

theorem selectedSeat_read {q:Nat} (hq:q≤4) (h:Fin 15×Fin q):
    smGroupOf (smGroupU L) (selectedSeat hq h)=h.1:=by
  rw [smRowGroup_read]
  change SM27.group ((smRowEquiv L) ((smRowEquiv L).symm (selectedLabel hq h)))=h.1
  rw [Equiv.apply_symm_apply]
  exact pick_group h.1 (Fin.castLEEmb hq h.2)

theorem selectedVel_read {q:Nat} (hq:q≤4) (h:Fin 15×Fin q) (e:Fin q):
    selectedVel hq h (receiverSel hq e)=if e=h.2 then 1 else 0:=by
  calc
    _=if Fin.castLEEmb hq e=Fin.castLEEmb hq h.2 then 1 else 0:=
      source_pick_read h.1 (Fin.castLEEmb hq h.2) (Fin.castLEEmb hq e)
    _=_:=by
      by_cases he:e=h.2
      · have hi:Fin.castLEEmb hq e=Fin.castLEEmb hq h.2:=
          congrArg (Fin.castLEEmb hq) he
        rw [if_pos hi,if_pos he]
      · have hi:Fin.castLEEmb hq e≠Fin.castLEEmb hq h.2:=
          fun eq=>he ((Fin.castLEEmb hq).injective eq)
        rw [if_neg hi,if_neg he]

theorem markedSingletonAmbient_onto {q:Nat} (hq:q≤4):
    letI:Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
    Function.Surjective (augmentMatrix (smActualFree L sourceEval)
      (receiverRadial (K:=ℂ) (receiverSel hq)).transpose
      (smGroupCorr (selectedSeat hq) (selectedVel hq))).mulVec:=by
  classical
  let _ :Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
  rw [smActualFree_normal]
  exact smGroup_ambient_surj (smGroupU L) (selectedSeat hq)
    (receiverRadial (K:=ℂ) (receiverSel hq)).transpose (selectedVel hq)
    ((smAfreePoly L).map (MvPolynomial.eval sourceEval)) source_free_onto
    (smGroupTarget_coordinate_onto2039 (receiverSel hq) (smGroupU L)
      (selectedSeat hq) (selectedVel hq) (selectedSeat_read hq) (selectedVel_read hq))

def radialEquiv {q:Nat} (hq:q≤4):Unselected (receiverSel hq)≃Fin (27-q):=by
  classical
  let _ :Fintype (Unselected (receiverSel hq)):=Fintype.ofFinite _
  have h:=Fintype.card_congr (receiverCoordEquiv (receiverSel hq))
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)

#print axioms pick_group
#print axioms pick_nonbase
#print axioms pick_injective
#print axioms source_tail_read
#print axioms source_free_eq
#print axioms source_free_onto
#print axioms source_pick_read
#print axioms selectedSeat_read
#print axioms selectedVel_read
#print axioms markedSingletonAmbient_onto
#print axioms radialEquiv
end
end RectangularH3.FBOriginalV24.SM27Singleton
