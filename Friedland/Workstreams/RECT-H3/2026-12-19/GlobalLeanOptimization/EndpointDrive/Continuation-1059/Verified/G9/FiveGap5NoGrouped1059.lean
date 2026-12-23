import GroupedBalance0411
import FiveGap5NoGroupedProfile1059
import FiveGapFiveGroupedBudget0812
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators
theorem five_gap5_eight_no_grouped1059 {m : ℕ}
 (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) :
 ¬activeGroupedHit0411 5 (2*m) (2*m+5) := by
 intro h
 change ActiveGroupedGate0411 5 (2*m) (2*m+5) (expected 5 (2*m) (2*m+5)) at h
 rw [expected_five_gap_five_even0812 (by omega : 9≤m)] at h
 obtain ⟨M,n,d,A,h⟩ := h
 obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
 have hd (i : Fin 5) : M i+M (finRotate 5 i)=2*m+(d i).val := by
   have h:=hclass i
   have hb:=hM (finRotate 5 i)
   omega
 have hdsum : (∑ i:Fin 5,(d i).val)=6 := by
   have htotal:=congrArg (fun f : Fin 5→ℕ=>∑ i,f i) (funext hd)
   change (∑ i:Fin 5,(M i+M (finRotate 5 i)))=∑ i:Fin 5,(2*m+(d i).val) at htotal
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at htotal
   rw [Equiv.sum_comp (finRotate 5) M,hR] at htotal
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
   omega
 have hW (i : Fin 5) : (d i).val≤2 := by
   by_contra! hi
   have hMi : 0<M i := by have hh:=hd i;have hb:=hM (finRotate 5 i);omega
   have hj : ∃ g,0<A i g := by
     by_contra! hn
     have hz : ∀ g,A i g=0 := fun g => by have hh:=hn g;omega
     have hh:=hrow i
     simp only [hz,Finset.sum_const_zero] at hh
     omega
   obtain ⟨g,hg⟩:=hj
   have hq : 0<groupedQuota0411 d A (d i) g := by
     unfold groupedQuota0411
     have hs : (if d i=d i then A i g else 0)≤∑ j:Fin 5,if d j=d i then A j g else 0 :=
       Finset.single_le_sum (f:=fun j:Fin 5=>if d j=d i then A j g else 0) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
     rw [if_pos rfl] at hs
     exact hg.trans_le hs
   have hh:=hsize2 g (d i) hq
   have hf:=hfull g
   omega

 have hone : ∃ i : Fin 5,(d i).val=2 := by
   by_contra! hn
   have hle (i : Fin 5) : (d i).val≤1 := by have :=hW i;have :=hn i;omega
   have ht := Finset.sum_le_sum (s:=Finset.univ)
       (fun i (_ : i∈(Finset.univ:Finset (Fin 5)))=>hle i)
   rw [hdsum] at ht
   norm_num at ht
 obtain ⟨i,hi⟩:=hone
 let j:Fin n:=d i
 have hj:j.val=2:=hi
 let T (g:Fin 5):=2*m+5-(M g+M ((finRotate 5).symm g))
 have hT (g:Fin 5) : T g=5-(d ((finRotate 5).symm g)).val := by
   have hh:=hd ((finRotate 5).symm g)
   rw [Equiv.apply_symm_apply] at hh
   dsimp[T]
   omega
 have hCap (g:Fin 5) :
    groupedQuota0411 d A j g≤
      if (d ((finRotate 5).symm g)).val=0 then 5*((2*m-M g)/3) else 0 := by
   by_cases hzero : (d ((finRotate 5).symm g)).val=0
   · rw [if_pos hzero]
     have ht:T g=5 := by rw[hT,hzero]
     have hK' := hK g
     change (∑ k:Fin n, (k.val+1)*((groupedQuota0411 d A k g+T g-1)/T g))≤2*m-M g at hK'
     rw [ht] at hK'
     have hslot:=(Finset.single_le_sum
        (f:=fun k:Fin n=>(k.val+1)*((groupedQuota0411 d A k g+5-1)/5))
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)).trans hK'
     rw [hj] at hslot
     omega
   · rw [if_neg hzero]
     by_contra! hpos
     have hsz:=hsize2 g j hpos
     change 2*j.val+1≤T g at hsz
     rw [hj,hT] at hsz
     omega
 have hMass : (∑ g:Fin 5, groupedQuota0411 d A j g) =
      ∑ k:Fin 5, if (d k).val=2 then M k else 0 := by
   unfold groupedQuota0411
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro k _
   by_cases he : d k=j
   · 
     simp [he,hj,hrow k]
   · have hv:(d k).val≠2:=fun h=>he (Fin.ext (h.trans hj.symm))
     simp [he,hv]
 have hSum:=Finset.sum_le_sum (s:=Finset.univ)
    (fun g (_ : g∈(Finset.univ:Finset (Fin 5)))=>hCap g)
 rw [hMass] at hSum
 simp only [Fin.sum_univ_succ] at hdsum hSum
 change ((d 0).val+((d 1).val+((d 2).val+((d 3).val+(d 4).val))))=6 at hdsum
 have hD0 : M 0+M 1=2*m+(d 0).val := by
   have hh:=hd (0:Fin 5)
   rwa [show finRotate 5 (0:Fin 5)=1 by decide] at hh
 have hD1 : M 1+M 2=2*m+(d 1).val := by
   have hh:=hd (1:Fin 5)
   rwa [show finRotate 5 (1:Fin 5)=2 by decide] at hh
 have hD2 : M 2+M 3=2*m+(d 2).val := by
   have hh:=hd (2:Fin 5)
   rwa [show finRotate 5 (2:Fin 5)=3 by decide] at hh
 have hD3 : M 3+M 4=2*m+(d 3).val := by
   have hh:=hd (3:Fin 5)
   rwa [show finRotate 5 (3:Fin 5)=4 by decide] at hh
 have hD4 : M 4+M 0=2*m+(d 4).val := by
   have hh:=hd (4:Fin 5)
   rwa [show finRotate 5 (4:Fin 5)=0 by decide] at hh

 have hBad:=five_gap5_width_two_profile1059 m (M 0) (M 1) (M 2) (M 3) (M 4)
  (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val hm
  (hW 0) (hW 1) (hW 2) (hW 3) (hW 4) (by omega)
  hD0 hD1 hD2 hD3 hD4
 simp only [show (finRotate 5).symm (0:Fin 5)=4 by decide] at hSum
 change ((if (d 0).val=2 then M 0 else 0)+
   ((if (d 1).val=2 then M 1 else 0)+
    ((if (d 2).val=2 then M 2 else 0)+
    ((if (d 3).val=2 then M 3 else 0)+(if (d 4).val=2 then M 4 else 0)))))≤
   ((if (d 4).val=0 then 5*((2*m-M 0)/3) else 0)+
   ((if (d 0).val=0 then 5*((2*m-M 1)/3) else 0)+
   ((if (d 1).val=0 then 5*((2*m-M 2)/3) else 0)+
   ((if (d 2).val=0 then 5*((2*m-M 3)/3) else 0)+(if (d 3).val=0 then 5*((2*m-M 4)/3) else 0))))) at hSum
 omega
#print axioms five_gap5_eight_no_grouped1059
end RectangularH3.Backwards107
