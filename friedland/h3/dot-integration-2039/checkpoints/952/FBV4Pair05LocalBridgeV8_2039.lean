import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal
import FBPair5ActualAugmentationV5_2039

/- Original hard pair5, marked width4 sender -> singleton receiver of
   height6.  The exact symbolic source tuple and selected 91 physical
   correction directions are merely reindexed into the full template.
   No reuse of an unphysical separate receiver basis or new rank test. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_local_pair5_marked_singleton : V4LocalWitness 5 := by
  classical
  let _ :Fintype (Unselected pair5ReceiverSelect):=Fintype.ofFinite _
  have cRad:Fintype.card (Unselected pair5ReceiverSelect)=19:=by
    have h:=Fintype.card_congr (receiverCoordEquiv pair5ReceiverSelect)
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let row:Pair5Rows≃Fin 71:=Fintype.equivOfCardEq (pair5_rows_exact.trans (Fintype.card_fin _).symm)
  let rRad:Unselected pair5ReceiverSelect≃Fin 19:=Fintype.equivOfCardEq (cRad.trans (Fintype.card_fin _).symm)
  let D:V4LocalFactors 5:={
    X:=fun l a=>pair5X (row.symm l) a
    Y:=fun l b=>pair5Y (row.symm l) b
    RX:=fun l j=>if j=(rRad.symm l).val then 1 else 0
    RY:=fun _ _=>1
    sameX:=by intro l l' h hs;cases hs
    sameY:=by intro l l' b b' h h' hs;cases hs }
  let u:Pair5Tails→LU 5:=fun t=>⟨(pair5TailCell t).1.val*3+(pair5TailCell t).2.val,by
    change (pair5TailCell t).1.val*3+(pair5TailCell t).2.val<57
    omega⟩
  let b0:LBdst 5:=⟨0,by decide⟩
  let h:Pair5Directions→LCorr 5
    | .inl l=>.inl (row l,b0)
    | .inr (.inl ci)=>.inr (.inr (.inl (.inl (ci.2,ci.1),b0)))
    | .inr (.inr b)=>.inr (.inr (.inl (.inr (⟨if b then 1 else 0,by cases b <;> decide⟩,⟨0,by decide⟩),b0)))
  have recvA (j:Fin 25):v4localRecvA 5 j=j:=by
    apply Fin.ext
    change j.val/1=j.val
    omega
  have recvB (j:Fin 25):v4localRecvB 5 j=b0:=by
    apply Fin.ext
    change j.val%1=0
    omega
  have freeA (t:Pair5Tails):v4localFreeA 5 (u t)=⟨(pair5TailCell t).1.val+6,by change (pair5TailCell t).1.val+6<25;omega⟩:=by
    apply Fin.ext
    change 6+((pair5TailCell t).1.val*3+(pair5TailCell t).2.val)/3=(pair5TailCell t).1.val+6
    omega
  have freeB (t:Pair5Tails):v4localFreeB 5 (u t)=⟨(pair5TailCell t).2.val+1,by change (pair5TailCell t).2.val+1<4;omega⟩:=by
    apply Fin.ext
    change 1+((pair5TailCell t).1.val*3+(pair5TailCell t).2.val)%3=(pair5TailCell t).2.val+1
    omega
  have sameIte (p:Prop) (d1 d2:Decidable p) (x y:ℂ):
      @ite ℂ p d1 x y=@ite ℂ p d2 x y:=
    congrArg (fun d:Decidable p=>@ite ℂ p d x y) (Subsingleton.elim _ _)
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full row (Equiv.refl (Fin 25)) u rRad h
    (v4localA 5 D) (v4localB 5 D) (v4localCorr 5 D)
    (pair5A0 (K:=ℂ)) (receiverRadial (K:=ℂ) pair5ReceiverSelect).transpose
    (fun j=>outer (pair5DirV j) (pair5DirW j))
  · intro l t
    rw [pair5_free_physical_read]
    change _=pair5X (row.symm (row l)) (v4localFreeA 5 (u t))*pair5Y (row.symm (row l)) (v4localFreeB 5 (u t))
    rw [Equiv.symm_apply_apply,freeA,freeB]
    rfl
  · intro l j
    have hl:(rRad l).val<v4lNr 5:=(rRad l).isLt
    have hr:(⟨(rRad l).val,hl⟩:LOdst 5)=rRad l:=Fin.ext rfl
    simp [v4localB,hl,D,receiverRadial,recvA]
    rw [hr,rRad.symm_apply_apply]
    exact sameIte (j=l.val) _ _ 1 0
  · intro j l a
    rcases j with q|(ci|b)
    · change (if l=q then (1:ℂ) else 0)*pair5X q a=
        if row l=row q then pair5X (row.symm (row q)) (v4localRecvA 5 a)*
          (if v4localRecvB 5 a=b0 then 1 else 0) else 0
      rw [Equiv.symm_apply_apply,recvA,recvB]
      by_cases e:l=q
      · rw [if_pos e,if_pos (congrArg row e)]
        simp
      · have er:row l≠row q:=fun z=>e (row.injective z)
        rw [if_neg e,if_neg er,zero_mul]
    · have old:(Fin.castLEEmb (by decide:6≤25) ci.2)=v4localPrivateOwner 5 (.inl (ci.2,ci.1)):=rfl
      have xa:(Fin.castLEEmb (by decide:6≤25) ci.2)=v4localPrivateA 5 (.inl (ci.2,ci.1)):=rfl
      have yb:(⟨ci.1.val+1,by omega⟩:Fin 4)=v4localPrivateB 5 (.inl (ci.2,ci.1)):=by
        apply Fin.ext
        change ci.1.val+1=1+ci.1.val
        omega
      have ea:v4localPrivateOwner 5 (.inl (ci.2,ci.1))=v4localPrivateA 5 (.inl (ci.2,ci.1)):=old.symm.trans xa
      simp [h,outer,pair5DirV,pair5DirW,v4localCorr,D,recvA,recvB,old,yb]
      rw [ea]
      exact sameIte (a=v4localPrivateA 5 (.inl (ci.2,ci.1))) _ _
        (pair5X l (v4localPrivateA 5 (.inl (ci.2,ci.1)))*pair5Y l (v4localPrivateB 5 (.inl (ci.2,ci.1)))) 0
    · cases b <;> simp [h,outer,pair5DirV,pair5DirW,v4localCorr,D,recvA,recvB,pair5ExtraA,
        v4localPrivateOwner,v4localPrivateA,v4localPrivateB]
      · exact sameIte (a=(0:Fin 25)) _ _ (pair5X l 6*pair5Y l 0) 0
      · exact sameIte (a=(0:Fin 25)) _ _ (pair5X l 7*pair5Y l 0) 0
  · exact pair5_actual_augmented (K:=ℂ)

#print axioms v4_local_pair5_marked_singleton
end
end RectangularH3.FBOriginalV24
