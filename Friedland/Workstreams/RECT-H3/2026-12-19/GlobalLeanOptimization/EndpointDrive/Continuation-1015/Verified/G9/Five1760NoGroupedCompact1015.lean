import Five1760Profile1015
import GroupedBalance0411
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators
theorem five_17_60_no_grouped1015 : ¬activeGroupedHit0411 5 17 60 := by
 intro h
 change ActiveGroupedGate0411 5 17 60 (expected 5 17 60) at h
 rw [show expected 5 17 60=64 by decide +kernel] at h
 obtain ⟨M,n,d,A,h⟩ := h
 obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
 let N (i : Fin 5) := 17-M i
 have hNM (i : Fin 5) : N i+M i=17 := by have hm:=hM i; dsimp [N]; omega
 have hd (i : Fin 5) : N i+N (finRotate 5 i)+(d i).val=17 := by
   have hh:=hclass i
   have ha:=hNM i
   have hb:=hNM (finRotate 5 i)
   dsimp [N] at *
   omega
 have hsumN : ∑ i:Fin 5,N i=21 := by
   have he := congrArg (fun f : Fin 5→ℕ=>∑ i,f i) (funext hNM)
   change (∑ i:Fin 5,(N i+M i))=∑ i:Fin 5,17 at he
   rw [Finset.sum_add_distrib,hR] at he
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
   omega
 have hpair (i : Fin 5) : N i+N (finRotate 5 i)≤17 := by have h:=hd i;omega
 have hsource (i : Fin 5) (hi : 0<M i) : ∃ g,0<A i g := by
   by_contra! hn
   have hz : ∀ g,A i g=0 := fun g=>by have hh:=hn g;omega
   have hh:=hrow i
   simp only [hz,Finset.sum_const_zero] at hh
   omega
 have hquot (i g : Fin 5) (hi : 0<A i g) : 0<groupedQuota0411 d A (d i) g := by
   unfold groupedQuota0411
   have hs : (if d i=d i then A i g else 0)≤∑ j:Fin 5,if d j=d i then A j g else 0 :=
     Finset.single_le_sum (f:=fun j:Fin 5=>if d j=d i then A j g else 0) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
   rw [if_pos rfl] at hs
   exact hi.trans_le hs
 have hrowPos (i : Fin 5) : N i=17 ∨ 0<N (finRotate 5 i) := by
   by_cases hzero:M i=0
   · left
     have h:=hNM i
     omega
   · obtain ⟨g,hg⟩ := hsource i (by omega)
     have hs:=hsize i g
     have ha : A i g≤M i := by
       rw [←hrow i]
       exact Finset.single_le_sum (f:=A i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)
     have hb:=hd i
     have hc:=hNM i
     omega
 have hpos := five_first_excess_17_POS1015 N hsumN hpair hrowPos
 let T (g : Fin 5) := 60-(M g+M ((finRotate 5).symm g))
 let Cost (g : Fin 5) (j : Fin n) := (j.val+1)*((groupedQuota0411 d A j g+T g-1)/T g)
 have hT (g : Fin 5) : 0<T g := by
   have h:=hct g
   dsimp [T];omega
 have hBudget (g : Fin 5) : (∑ j:Fin n,Cost g j)≤N g := hK g
 have hcost (g : Fin 5) (j : Fin n) (hj : 0<groupedQuota0411 d A j g) :
     j.val+1≤Cost g j := by
   have hq : 1≤(groupedQuota0411 d A j g+T g-1)/T g :=
     (Nat.le_div_iff_mul_le (hT g)).mpr (by omega)
   exact Nat.le_trans (by simp) (Nat.mul_le_mul_left (j.val+1) hq)
 have hslot (i g : Fin 5) (hi : 0<A i g) : (d i).val+1≤N g :=
   (hcost g (d i) (hquot i g hi)).trans
     ((Finset.single_le_sum (f:=Cost g) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (d i))).trans (hBudget g))
 have hroute (i : Fin 5) : ∃ g : Fin 5,i≠g ∧ finRotate 5 i≠g ∧ N i+N (finRotate 5 i)+N g≥18 := by
   have hp:=hpos i
   have hnm:=hNM i
   obtain ⟨g,hg⟩:=hsource i (by omega)
   obtain ⟨hne,hnext⟩:=hlegal i g hg
   have hs:=hslot i g hg
   have hh:=hd i
   exact ⟨g,hne,hnext,by omega⟩
 obtain ⟨big,hbig,hsml⟩ := five_first_excess_17_BIG1015 N hsumN (fun i=>(hpos i).1) hroute
 let i0 := finRotate 5 big
 let i1 := finRotate 5 i0
 let i2 := finRotate 5 i1
 have hidx : i0≠big ∧ i1≠big ∧ i2≠big ∧ finRotate 5 i2≠big ∧
     i0≠i1 ∧ i0≠i2 ∧ i1≠i2 := by
   fin_cases big <;> decide
 have hsmall0:=hsml i0 hidx.1
 have hsmall1:=hsml i1 hidx.2.1
 have hsmall2:=hsml i2 hidx.2.2.1
 have hsmall3:=hsml (finRotate 5 i2) hidx.2.2.2.1
 have hwidth (i : Fin 5) (h1 : N i≤2) (h2 : N (finRotate 5 i)≤2) : 13≤(d i).val := by
   have hh:=hd i
   omega
 have hw0:=hwidth i0 hsmall0 hsmall1
 have hw1:=hwidth i1 hsmall1 hsmall2
 have hw2:=hwidth i2 hsmall2 hsmall3
 have hforce (i : Fin 5) (hw : 13≤(d i).val) (g : Fin 5) (hg : 0<A i g) : g=big := by
   by_contra hn
   have hs:=hsml g hn
   have hc:=hslot i g hg
   omega
 have hAll (i : Fin 5) (hw : 13≤(d i).val) : A i big=M i := by
   have hh:=hrow i
   rw [Finset.sum_eq_single big] at hh
   · exact hh
   · intro g _ hne
     by_contra! hn
     have he:=hforce i hw g (by omega)
     contradiction
   · intro hn; exact False.elim (hn (Finset.mem_univ big))
 have hQpos (i : Fin 5) (hw : 13≤(d i).val) : 0<groupedQuota0411 d A (d i) big := by
   have hnm:=hNM i
   have hp:=hpos i
   have ha:=hAll i hw
   exact hquot i big (by omega)
 have hsame (i j : Fin 5) (hi : 13≤(d i).val) (hj : 13≤(d j).val) : d i=d j := by
   by_contra hn
   have hs0:=hcost big (d i) (hQpos i hi)
   have hs1:=hcost big (d j) (hQpos j hj)
   have hSum : Cost big (d i)+Cost big (d j)≤∑ k:Fin n,Cost big k := by
     have he := Finset.sum_le_sum_of_subset_of_nonneg
       (s:={d i,d j}) (t:=Finset.univ) (f:=Cost big) (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
     simpa [Finset.sum_pair hn] using he
   have hb:=hBudget big
   have hp:=hpos big
   omega
 have he1:=hsame i0 i1 hw0 hw1
 have he2:=hsame i0 i2 hw0 hw2
 let Q := groupedQuota0411 d A (d i0) big
 have hQsum : M i0+M i1+M i2≤Q := by
   have hs := Finset.sum_le_sum_of_subset_of_nonneg
     (s:={i0,i1,i2}) (t:=Finset.univ)
     (f:=fun i=>if d i=d i0 then A i big else 0) (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
   have hne01:=hidx.2.2.2.2.1
   have hne02:=hidx.2.2.2.2.2.1
   have hne12:=hidx.2.2.2.2.2.2
   simpa [Nat.add_assoc,Q,groupedQuota0411,hne01,hne02,hne12,←he1,←he2,hAll i0 hw0,hAll i1 hw1,hAll i2 hw2] using hs
 have hQ45 : 45≤Q := by
   have h0:=hNM i0
   have h1:=hNM i1
   have h2:=hNM i2
   omega
 have hprev : (finRotate 5).symm big≠big := by fin_cases big <;> decide
 have hT44 : T big≤44 := by
   have h0:=hNM big
   have h1:=hNM ((finRotate 5).symm big)
   have h2:=hsml ((finRotate 5).symm big) hprev
   have hp:=hpos big
   dsimp [T]
   omega
 have hdiv : 2≤(Q+T big-1)/T big := by
   apply (Nat.le_div_iff_mul_le (hT big)).mpr
   omega
 have hcost28 : 28≤Cost big (d i0) := by
   change 28≤((d i0).val+1)*((Q+T big-1)/T big)
   have h14 : 14≤(d i0).val+1 := by omega
   exact Nat.mul_le_mul h14 hdiv
 have hcostN := (Finset.single_le_sum (f:=Cost big) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (d i0))).trans (hBudget big)
 have hposBig:=hpos big
 omega
#print axioms five_17_60_no_grouped1015
end RectangularH3.Backwards107
