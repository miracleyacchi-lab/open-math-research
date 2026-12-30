import FBV4LocalOriginalTemplateV4_2039
import FBV4SubfamilyIntoFullLocal
import FBPair27MarkedSingletonFiniteV2

/- Actual marked source -> singleton receiver, original pairs10/11.
   No certificate rank recomputation.  Same 78 true marks, 63 physical
   free columns and selected ordinary B corrections from the grouped
   source proof.  Only literal coordinate reindexing into full local
   family. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_local_pair10_marked_singleton : V4LocalWitness 10 := by
  classical
  obtain ⟨X,Y,rad,lab,radInj,onto⟩:=pair27_marked_singleton_actual (K:=ℂ) (g:=3) (by decide +kernel)
  let D:V4LocalFactors 10:={
    X:=X
    Y:=Y
    RX:=fun l j=>if j=rad l then 1 else 0
    RY:=fun _ _=>1
    sameX:=by intro l l' h hs;cases hs
    sameY:=by intro l l' b b' h h' hs;cases hs }
  let u:Fin 21×Fin 3→LU 10:=fun t=>⟨t.1.val*3+t.2.val,by change t.1.val*3+t.2.val<63;omega⟩
  let h:MarkedLocalDirections (Fin 3) (Fin 5) (Fin 3)→LCorr 10:=fun j=>.inl (lab j,0)
  let A0:Matrix (Fin 78) (Fin 21×Fin 3) ℂ:=fun o t=>X o ⟨t.1.val+6,by omega⟩*Y o ⟨t.2.val+1,by omega⟩
  let B0:Matrix (Fin (27-3)) (Fin 27) ℂ:=fun l j=>if j=rad l then 1 else 0
  let C0:MarkedLocalDirections (Fin 3) (Fin 5) (Fin 3)→Matrix (Fin 78) (Fin 27) ℂ:=
      fun j o a=>if o=lab j then X (lab j) a else 0
  have freeA (t:Fin 21×Fin 3):v4localFreeA 10 (u t)=⟨t.1.val+6,by omega⟩ := by
    apply Fin.ext
    change 6+(t.1.val*3+t.2.val)/3=t.1.val+6
    omega
  have freeB (t:Fin 21×Fin 3):v4localFreeB 10 (u t)=⟨t.2.val+1,by omega⟩ := by
    apply Fin.ext
    change 1+(t.1.val*3+t.2.val)%3=t.2.val+1
    omega
  have recvA (j:Fin 27):v4localRecvA 10 j=j:=by
    apply Fin.ext
    change j.val/1=j.val
    omega
  have recvB (j:Fin 27):v4localRecvB 10 j=0:=Subsingleton.elim _ _
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full
    (Equiv.refl (Fin 78)) (Equiv.refl (Fin 27)) u id h
    (v4localA 10 D) (v4localB 10 D) (v4localCorr 10 D) A0 B0 C0
  · intro o t
    change A0 o t=X o (v4localFreeA 10 (u t))*Y o (v4localFreeB 10 (u t))
    rw [freeA,freeB]
  · intro l j
    have hl:l.val<v4lNr 10:=l.isLt
    simp [v4localB,hl,D,B0,recvA,recvB]
  · intro j o a
    by_cases e:o=lab j <;> simp [h,C0,v4localCorr,D,recvA,recvB,e]
  · exact onto

#print axioms v4_local_pair10_marked_singleton

theorem v4_local_pair11_marked_singleton : V4LocalWitness 11 := by
  classical
  obtain ⟨X,Y,rad,lab,radInj,onto⟩:=pair27_marked_singleton_actual (K:=ℂ) (g:=4) (by decide +kernel)
  let D:V4LocalFactors 11:={
    X:=X
    Y:=Y
    RX:=fun l j=>if j=rad l then 1 else 0
    RY:=fun _ _=>1
    sameX:=by intro l l' h hs;cases hs
    sameY:=by intro l l' b b' h h' hs;cases hs }
  let u:Fin 21×Fin 3→LU 11:=fun t=>⟨t.1.val*3+t.2.val,by change t.1.val*3+t.2.val<63;omega⟩
  let h:MarkedLocalDirections (Fin 3) (Fin 5) (Fin 4)→LCorr 11:=fun j=>.inl (lab j,0)
  let A0:Matrix (Fin 78) (Fin 21×Fin 3) ℂ:=fun o t=>X o ⟨t.1.val+6,by omega⟩*Y o ⟨t.2.val+1,by omega⟩
  let B0:Matrix (Fin (27-4)) (Fin 27) ℂ:=fun l j=>if j=rad l then 1 else 0
  let C0:MarkedLocalDirections (Fin 3) (Fin 5) (Fin 4)→Matrix (Fin 78) (Fin 27) ℂ:=
      fun j o a=>if o=lab j then X (lab j) a else 0
  have freeA (t:Fin 21×Fin 3):v4localFreeA 11 (u t)=⟨t.1.val+6,by omega⟩ := by
    apply Fin.ext
    change 6+(t.1.val*3+t.2.val)/3=t.1.val+6
    omega
  have freeB (t:Fin 21×Fin 3):v4localFreeB 11 (u t)=⟨t.2.val+1,by omega⟩ := by
    apply Fin.ext
    change 1+(t.1.val*3+t.2.val)%3=t.2.val+1
    omega
  have recvA (j:Fin 27):v4localRecvA 11 j=j:=by
    apply Fin.ext
    change j.val/1=j.val
    omega
  have recvB (j:Fin 27):v4localRecvB 11 j=0:=Subsingleton.elim _ _
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full
    (Equiv.refl (Fin 78)) (Equiv.refl (Fin 27)) u id h
    (v4localA 11 D) (v4localB 11 D) (v4localCorr 11 D) A0 B0 C0
  · intro o t
    change A0 o t=X o (v4localFreeA 11 (u t))*Y o (v4localFreeB 11 (u t))
    rw [freeA,freeB]
  · intro l j
    have hl:l.val<v4lNr 11:=l.isLt
    simp [v4localB,hl,D,B0,recvA,recvB]
  · intro j o a
    by_cases e:o=lab j <;> simp [h,C0,v4localCorr,D,recvA,recvB,e]
  · exact onto

#print axioms v4_local_pair11_marked_singleton
end
end RectangularH3.FBOriginalV24
