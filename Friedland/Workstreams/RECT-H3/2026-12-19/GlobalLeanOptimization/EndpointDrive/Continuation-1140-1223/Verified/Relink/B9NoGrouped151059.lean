import P44RankTopScope1015
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

theorem four_9_15_no_grouped1059 : ¬activeGroupedHit0411 4 9 15 := by
  intro h
  change ActiveGroupedGate0411 4 9 15 (expected 4 9 15) at h
  rw [show expected 4 9 15=21 by decide] at h
  obtain ⟨M,n,d,A,h⟩ := h
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
  have hd (i : Fin 4) : M i+M (finRotate 4 i)=9+(d i).val := by
    have h:=hclass i
    have hb:=hM (finRotate 4 i)
    omega
  have hW (i : Fin 4) : (d i).val≤2 := by
    by_contra! hi
    have hMi : 0<M i := by have hh:=hd i;have hb:=hM (finRotate 4 i);omega
    have hj : ∃ g,0<A i g := by
      by_contra! hn
      have hz : ∀ g,A i g=0 := fun g => by have hh:=hn g;omega
      have hh:=hrow i
      simp only [hz,Finset.sum_const_zero] at hh
      omega
    obtain ⟨g,hg⟩:=hj
    have hq : 0<groupedQuota0411 d A (d i) g := by
      unfold groupedQuota0411
      have hs : (if d i=d i then A i g else 0)≤∑ j:Fin 4,if d j=d i then A j g else 0 :=
        Finset.single_le_sum (f:=fun j:Fin 4=>if d j=d i then A j g else 0)
          (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      rw [if_pos rfl] at hs
      exact hg.trans_le hs
    have hh:=hsize2 g (d i) hq
    have hf:=hfull g
    omega
  have h01:=hd (0:Fin 4)
  have h12:=hd (1:Fin 4)
  have h23:=hd (2:Fin 4)
  have h30:=hd (3:Fin 4)
  rw [show finRotate 4 (0:Fin 4)=1 by decide] at h01
  rw [show finRotate 4 (1:Fin 4)=2 by decide] at h12
  rw [show finRotate 4 (2:Fin 4)=3 by decide] at h23
  rw [show finRotate 4 (3:Fin 4)=0 by decide] at h30
  simp only [Fin.sum_univ_four] at hR
  have hM0:=hM 0
  have hM1:=hM 1
  have hM2:=hM 2
  have hM3:=hM 3
  have hW0:=hW 0
  have hW1:=hW 1
  have hW2:=hW 2
  have hW3:=hW 3
  have hOpp0 : (d 0).val+(d 2).val=3 := by omega
  have hOpp1 : (d 1).val+(d 3).val=3 := by omega
  have hWpos (i : Fin 4) : 0<(d i).val := by
    fin_cases i
    · change 0<(d 0).val; omega
    · change 0<(d 1).val; omega
    · change 0<(d 2).val; omega
    · change 0<(d 3).val; omega
  have hone : ∃ i : Fin 4, (d i).val=2 := by
    by_cases h : (d 0).val=2
    · exact ⟨0,h⟩
    · exact ⟨2,by omega⟩
  obtain ⟨i,hi⟩ := hone
  let j : Fin n := d i
  have hj:j.val=2:=hi
  let T (g:Fin 4):=15-(M g+M ((finRotate 4).symm g))
  have hT (g:Fin 4) : T g=6-(d ((finRotate 4).symm g)).val := by
    have hh:=hd ((finRotate 4).symm g)
    rw [Equiv.apply_symm_apply] at hh
    dsimp[T]
    omega
  have hCap (g : Fin 4) :
      groupedQuota0411 d A j g≤
        if (d ((finRotate 4).symm g)).val=1 then 5*((9-M g)/3) else 0 := by
    by_cases h1 : (d ((finRotate 4).symm g)).val=1
    · rw [if_pos h1]
      have ht:T g=5 := by rw [hT,h1]
      have hK' := hK g
      change (∑ k:Fin n,(k.val+1)*((groupedQuota0411 d A k g+T g-1)/T g))≤9-M g at hK'
      rw [ht] at hK'
      have hslot:=(Finset.single_le_sum
        (f:=fun k:Fin n=>(k.val+1)*((groupedQuota0411 d A k g+5-1)/5))
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)).trans hK'
      rw [hj] at hslot
      omega
    · rw [if_neg h1]
      by_contra! hpos
      have hsz:=hsize2 g j hpos
      change 2*j.val+1≤T g at hsz
      rw [hj,hT] at hsz
      have := hWpos ((finRotate 4).symm g)
      omega
  have hMass : (∑ g:Fin 4, groupedQuota0411 d A j g) =
      ∑ k:Fin 4, if (d k).val=2 then M k else 0 := by
    unfold groupedQuota0411
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : d k=j
    · simp [he,hj,hrow k]
    · have hv:(d k).val≠2:=fun h=>he (Fin.ext (h.trans hj.symm))
      simp [he,hv]
  have hSum:=Finset.sum_le_sum (s:=Finset.univ)
    (fun g (_ : g∈(Finset.univ:Finset (Fin 4)))=>hCap g)
  rw [hMass] at hSum
  simp only [Fin.sum_univ_four,show (finRotate 4).symm (0:Fin 4)=3 by decide,
    show (finRotate 4).symm (1:Fin 4)=0 by decide,
    show (finRotate 4).symm (2:Fin 4)=1 by decide,
    show (finRotate 4).symm (3:Fin 4)=2 by decide] at hSum
  have h0a : (d 0).val=1 ∨ (d 0).val=2 := by omega
  have h1a : (d 1).val=1 ∨ (d 1).val=2 := by omega
  rcases h0a with h0a|h0a <;> rcases h1a with h1a|h1a <;>
    (have h2a : (d 2).val=3-(d 0).val := by omega) <;>
    (have h3a : (d 3).val=3-(d 1).val := by omega) <;>
    rw [h0a] at h2a <;> rw [h1a] at h3a <;>
    norm_num [h0a,h1a,h2a,h3a] at hSum <;> omega

#print axioms four_9_15_no_grouped1059
end RectangularH3.Backwards107
