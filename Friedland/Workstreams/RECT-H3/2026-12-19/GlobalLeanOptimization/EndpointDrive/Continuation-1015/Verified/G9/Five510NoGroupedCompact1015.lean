import GroupedBalance0411
import Five510Profile1015
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators
theorem five_5_10_no_grouped1015 : ¬activeGroupedHit0411 5 5 10 := by
 intro h
 change ActiveGroupedGate0411 5 5 10 (expected 5 5 10) at h
 rw [show expected 5 5 10=14 by decide +kernel] at h
 obtain ⟨M,n,d,A,h⟩ := h
 obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
 have hd (i : Fin 5) : M i+M (finRotate 5 i)=5+(d i).val := by
   have h:=hclass i
   have hb:=hM (finRotate 5 i)
   omega
 have hdsum : (∑ i:Fin 5,(d i).val)=3 := by
   have htotal:=congrArg (fun f : Fin 5→ℕ=>∑ i,f i) (funext hd)
   change (∑ i:Fin 5,(M i+M (finRotate 5 i)))=∑ i:Fin 5,(5+(d i).val) at htotal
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
 let N (g : Fin 5) := (5-M g)*(10-(M g+M ((finRotate 5).symm g)))-(14-M g-M ((finRotate 5).symm g))
 have hDemand (g : Fin 5) : N g≤∑ j:Fin n,j.val*groupedQuota0411 d A j g := by
   have hh:=hX g
   dsimp [N] at hh ⊢
   omega
 have hMass := Finset.sum_le_sum (s:=Finset.univ) (fun g (_ : g∈(Finset.univ:Finset (Fin 5)))=>hDemand g)
 rw [grouped_weight_total0411 M d A hrow] at hMass
 simp only [Fin.sum_univ_succ] at hdsum hMass
 change ((d 0).val+((d 1).val+((d 2).val+((d 3).val+(d 4).val))))=3 at hdsum
 change N 0+(N 1+(N 2+(N 3+N 4)))≤
    (d 0).val*M 0+((d 1).val*M 1+((d 2).val*M 2+((d 3).val*M 3+(d 4).val*M 4))) at hMass
 have hD0 : M 0+M 1=5+(d 0).val := by
   have hh:=hd (0:Fin 5)
   rwa [show finRotate 5 (0:Fin 5)=1 by decide] at hh
 have hD1 : M 1+M 2=5+(d 1).val := by
   have hh:=hd (1:Fin 5)
   rwa [show finRotate 5 (1:Fin 5)=2 by decide] at hh
 have hD2 : M 2+M 3=5+(d 2).val := by
   have hh:=hd (2:Fin 5)
   rwa [show finRotate 5 (2:Fin 5)=3 by decide] at hh
 have hD3 : M 3+M 4=5+(d 3).val := by
   have hh:=hd (3:Fin 5)
   rwa [show finRotate 5 (3:Fin 5)=4 by decide] at hh
 have hD4 : M 4+M 0=5+(d 4).val := by
   have hh:=hd (4:Fin 5)
   rwa [show finRotate 5 (4:Fin 5)=0 by decide] at hh
 have hMass' : ((5-M 0)*(10-(M 0+M 4))-(14-M 0-M 4))+
     ((5-M 1)*(10-(M 1+M 0))-(14-M 1-M 0))+
     ((5-M 2)*(10-(M 2+M 1))-(14-M 2-M 1))+
     ((5-M 3)*(10-(M 3+M 2))-(14-M 3-M 2))+
     ((5-M 4)*(10-(M 4+M 3))-(14-M 4-M 3)) ≤
     (d 0).val*M 0+(d 1).val*M 1+(d 2).val*M 2+(d 3).val*M 3+(d 4).val*M 4 := by
   simpa only [N, show (finRotate 5).symm (0:Fin 5)=4 by decide, show (finRotate 5).symm (1:Fin 5)=0 by decide, show (finRotate 5).symm (2:Fin 5)=1 by decide, show (finRotate 5).symm (3:Fin 5)=2 by decide, show (finRotate 5).symm (4:Fin 5)=3 by decide,Nat.add_assoc] using hMass
 obtain ⟨hW',hBad⟩ := five510_profile1015 (M 0) (M 1) (M 2) (M 3) (M 4)
   (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val (hW 0) (hW 1) (hW 2) (hW 3) (hW 4)
   (by omega) hD0 hD1 hD2 hD3 hD4 hMass'
 have hall (i : Fin 5) : (d i).val≤1 := by
   fin_cases i
   · exact hW'.1
   · exact hW'.2.1
   · exact hW'.2.2.1
   · exact hW'.2.2.2.1
   · exact hW'.2.2.2.2
 have hbad : ∃ g : Fin 5, M g=2 ∧ M ((finRotate 5).symm g)=3 := by
   rcases hBad with h|h|h|h|h
   · exact ⟨0,h.1,by simpa only [show (finRotate 5).symm (0:Fin 5)=4 by decide] using h.2⟩
   · exact ⟨1,h.1,by simpa only [show (finRotate 5).symm (1:Fin 5)=0 by decide] using h.2⟩
   · exact ⟨2,h.1,by simpa only [show (finRotate 5).symm (2:Fin 5)=1 by decide] using h.2⟩
   · exact ⟨3,h.1,by simpa only [show (finRotate 5).symm (3:Fin 5)=2 by decide] using h.2⟩
   · exact ⟨4,h.1,by simpa only [show (finRotate 5).symm (4:Fin 5)=3 by decide] using h.2⟩
 obtain ⟨g,hg,hprev⟩ := hbad
 have hOne : ∃ i : Fin 5, (d i).val=1 := by
   by_contra! hnone
   have hz : ∀ i:Fin 5,(d i).val=0 := fun i=>by have hh:=hnone i;have hw:=hall i;omega
   simp [hz] at hdsum
 obtain ⟨i,hi⟩ := hOne
 let j : Fin n := d i
 have hj : j.val=1 := hi
 have hsum : (∑ k:Fin n,k.val*groupedQuota0411 d A k g)=groupedQuota0411 d A j g := by
   rw [Finset.sum_eq_single j]
   · rw [hj,one_mul]
   · intro k _ hne
     by_cases hzero : k.val=0
     · simp [hzero]
     · have h2 : 2≤k.val := by
         have hneq : k.val≠j.val := fun he=>hne (Fin.ext he)
         omega
       have hne' : ∀ i:Fin 5, d i≠k := by
         intro i he
         have hh:=hall i
         rw [he] at hh
         omega
       simp [groupedQuota0411,hne']
   · intro hn; exact False.elim (hn (Finset.mem_univ j))
 have hD:=hDemand g
 rw [hsum] at hD
 dsimp [N] at hD
 rw [hg,hprev] at hD
 norm_num at hD
 have hslots := Finset.single_le_sum
   (f:=fun k:Fin n=>(k.val+1)*((groupedQuota0411 d A k g+5-1)/5))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
 have hK' := hK g
 dsimp at hK'
 rw [hg,hprev] at hK'
 norm_num at hK'
 rw [hj] at hslots
 have he (k : Fin n) : groupedQuota0411 d A k g+5-1=groupedQuota0411 d A k g+4 := by omega
 simp only [he] at hslots
 omega
#print axioms five_5_10_no_grouped1015
end RectangularH3.Backwards107
