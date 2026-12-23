import B9LocalBudget1059
import B9C17ReceiverRow11140
import B9C17ReceiverRow21140
import B9C17ReceiverRow31140
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

theorem four_9_17_no_grouped1059 : ¬activeGroupedHit0411 4 9 17 := by
  classical
  intro h
  change ActiveGroupedGate0411 4 9 17 (expected 4 9 17) at h
  rw [show expected 4 9 17=22 by decide] at h
  obtain ⟨M,n,d,A,h⟩ := h
  have hNeed := four_grouped_receiver_need1059 M d A h
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
  have hd (i : Fin 4) : M i+M (finRotate 4 i)=9+(d i).val := by
    have h:=hclass i
    have hb:=hM (finRotate 4 i)
    omega
  have hW (i : Fin 4) : (d i).val≤3 := by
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
  have hOpp0 : (d 0).val+(d 2).val=4 := by omega
  have hOpp1 : (d 1).val+(d 3).val=4 := by omega
  have hDP (i : Fin 4) : M i+M (finRotate 4 i)-9=(d i).val := by have := hd i;omega
  have hTP (g : Fin 4) : 17-(M g+M ((finRotate 4).symm g))=8-(d ((finRotate 4).symm g)).val := by
    have hh:=hd ((finRotate 4).symm g)
    rw [Equiv.apply_symm_apply] at hh
    omega
  have hN (g : Fin 4) : ∃ x y : ℕ,
      let i:=g+1
      let j:=g+2
      let u:=(d i).val
      let v:=(d j).val
      let T:=8-(d ((finRotate 4).symm g)).val
      x≤M i ∧ y≤M j ∧
      (x=0 ∨ u+1≤x) ∧ (y=0 ∨ v+1≤y) ∧
      (x=0 ∨ 2*u+1≤T) ∧ (y=0 ∨ 2*v+1≤T) ∧
      (if u=v then (u+1)*((x+y+T-1)/T)
        else (u+1)*((x+T-1)/T)+(v+1)*((y+T-1)/T))≤9-M g ∧
      (9-M g)*T ≤ (22-M g-M ((finRotate 4).symm g))+u*x+v*y := by
    obtain ⟨x,y,hxy⟩ := hNeed g
    refine ⟨x,y,?_⟩
    unfold fourReceiverNeed1059 at hxy
    dsimp at hxy ⊢
    rw [hDP,hDP,hTP] at hxy
    exact hxy
  obtain ⟨x0,y0,h0⟩ := hN 0
  obtain ⟨x1,y1,h1⟩ := hN 1
  obtain ⟨x2,y2,h2⟩ := hN 2
  obtain ⟨x3,y3,h3⟩ := hN 3
  dsimp only at h0 h1 h2 h3
  simp only [show (0:Fin 4)+1=1 by decide,show (0:Fin 4)+2=2 by decide,
    show (1:Fin 4)+1=2 by decide,show (1:Fin 4)+2=3 by decide,
    show (2:Fin 4)+1=3 by decide,show (2:Fin 4)+2=0 by decide,
    show (3:Fin 4)+1=0 by decide,show (3:Fin 4)+2=1 by decide,
    show (finRotate 4).symm (0:Fin 4)=3 by decide,
    show (finRotate 4).symm (1:Fin 4)=0 by decide,
    show (finRotate 4).symm (2:Fin 4)=1 by decide,
    show (finRotate 4).symm (3:Fin 4)=2 by decide] at h0 h1 h2 h3
  have h0a : (d 0).val=1 ∨ (d 0).val=2 ∨ (d 0).val=3 := by omega
  have h1a : (d 1).val=1 ∨ (d 1).val=2 ∨ (d 1).val=3 := by omega
  rcases h0a with h0a|h0a|h0a <;> rcases h1a with h1a|h1a|h1a
  · have h2a : (d 2).val=3 := by omega
    have h3a : (d 3).val=3 := by omega
    apply b9_c17_receiver_case_11_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
  · have h2a : (d 2).val=3 := by omega
    have h3a : (d 3).val=2 := by omega
    apply b9_c17_receiver_case_12_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
  · have h2a : (d 2).val=3 := by omega
    have h3a : (d 3).val=1 := by omega
    apply b9_c17_receiver_case_13_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x3,y3, by simpa only [h0a,h1a,h2a] using h3⟩
  · have h2a : (d 2).val=2 := by omega
    have h3a : (d 3).val=3 := by omega
    apply b9_c17_receiver_case_21_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
  · have h2a : (d 2).val=2 := by omega
    have h3a : (d 3).val=2 := by omega
    apply b9_c17_receiver_case_22_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
  · have h2a : (d 2).val=2 := by omega
    have h3a : (d 3).val=1 := by omega
    apply b9_c17_receiver_case_23_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x0,y0, by simpa only [h1a,h2a,h3a] using h0⟩
      ⟨x3,y3, by simpa only [h0a,h1a,h2a] using h3⟩
  · have h2a : (d 2).val=1 := by omega
    have h3a : (d 3).val=3 := by omega
    apply b9_c17_receiver_case_31_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
      ⟨x2,y2, by simpa only [h3a,h0a,h1a] using h2⟩
  · have h2a : (d 2).val=1 := by omega
    have h3a : (d 3).val=2 := by omega
    apply b9_c17_receiver_case_32_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x1,y1, by simpa only [h2a,h3a,h0a] using h1⟩
      ⟨x2,y2, by simpa only [h3a,h0a,h1a] using h2⟩
  · have h2a : (d 2).val=1 := by omega
    have h3a : (d 3).val=1 := by omega
    apply b9_c17_receiver_case_33_1140 (M 0) (M 1) (M 2) (M 3) hM0 hM1 hM2 hM3
      (by simpa only [h0a] using h01) (by simpa only [h1a] using h12)
      (by simpa only [h2a] using h23) (by simpa only [h3a] using h30)
      ⟨x2,y2, by simpa only [h3a,h0a,h1a] using h2⟩
      ⟨x3,y3, by simpa only [h0a,h1a,h2a] using h3⟩

#print axioms four_9_17_no_grouped1059
end RectangularH3.Backwards107
