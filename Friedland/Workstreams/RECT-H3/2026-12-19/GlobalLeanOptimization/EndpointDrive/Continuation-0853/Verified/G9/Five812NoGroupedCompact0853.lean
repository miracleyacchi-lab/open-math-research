import FiveGapFourGroupedMass0711
import FiveGapFourM4CompactMass0853
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Mass equality at m=4 forces targets of weights 0 or 3; a
width-one owner has four labels, impossible with integral packets.
This only excludes the existing grouped construction, not GridSpan. -/
theorem five_8_12_no_grouped_compact0853 :
    ¬activeGroupedHit0411 5 8 12 := by
  intro h
  change ActiveGroupedGate0411 5 8 12 (expected 5 8 12) at h
  rw [show expected 5 8 12=21 by decide +kernel] at h
  obtain ⟨M,n,d,A,h⟩ := h
  obtain ⟨hW,hSum,hD,hMass⟩ := five_gap_four_grouped_mass0711 (m:=4) (by decide) M d A h
  let N (g : Fin 5) : ℕ := ((8-M g)*(12-(M g+M ((finRotate 5).symm g))))-
      (21-M g-M ((finRotate 5).symm g))
  change (∑ g : Fin 5,N g)≤∑ i : Fin 5,(d i).val*M i at hMass
  simp only [Fin.sum_univ_succ] at hSum hMass
  change (d 0).val+((d 1).val+((d 2).val+((d 3).val+(d 4).val)))=2 at hSum
  change N 0+(N 1+(N 2+(N 3+N 4)))≤
    (d 0).val*M 0+((d 1).val*M 1+((d 2).val*M 2+((d 3).val*M 3+(d 4).val*M 4))) at hMass
  have hD0 : M 0+M 1=8+(d 0).val := by
    have hh := hD (0:Fin 5)
    rwa [show finRotate 5 (0:Fin 5)=1 by decide] at hh
  have hW0 := hW (0:Fin 5)
  have hD1 : M 1+M 2=8+(d 1).val := by
    have hh := hD (1:Fin 5)
    rwa [show finRotate 5 (1:Fin 5)=2 by decide] at hh
  have hW1 := hW (1:Fin 5)
  have hD2 : M 2+M 3=8+(d 2).val := by
    have hh := hD (2:Fin 5)
    rwa [show finRotate 5 (2:Fin 5)=3 by decide] at hh
  have hW2 := hW (2:Fin 5)
  have hD3 : M 3+M 4=8+(d 3).val := by
    have hh := hD (3:Fin 5)
    rwa [show finRotate 5 (3:Fin 5)=4 by decide] at hh
  have hW3 := hW (3:Fin 5)
  have hD4 : M 4+M 0=8+(d 4).val := by
    have hh := hD (4:Fin 5)
    rwa [show finRotate 5 (4:Fin 5)=0 by decide] at hh
  have hW4 := hW (4:Fin 5)
  have hMass' : ((8-M 0)*(12-(M 0+M 4))-(21-M 0-M 4))+
      ((8-M 1)*(12-(M 1+M 0))-(21-M 1-M 0))+
      ((8-M 2)*(12-(M 2+M 1))-(21-M 2-M 1))+
      ((8-M 3)*(12-(M 3+M 2))-(21-M 3-M 2))+
      ((8-M 4)*(12-(M 4+M 3))-(21-M 4-M 3)) ≤
      (d 0).val*M 0+(d 1).val*M 1+(d 2).val*M 2+(d 3).val*M 3+(d 4).val*M 4 := by
    simpa only [N, show (finRotate 5).symm (0:Fin 5)=4 by decide,
      show (finRotate 5).symm (1:Fin 5)=0 by decide,show (finRotate 5).symm (2:Fin 5)=1 by decide,
      show (finRotate 5).symm (3:Fin 5)=2 by decide,show (finRotate 5).symm (4:Fin 5)=3 by decide,
      Nat.add_assoc] using hMass
  have hProf := gap_four_m4_profile0853 (M 0) (M 1) (M 2) (M 3) (M 4)
    (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val hW0 hW1 hW2 hW3 hW4
    (by omega) hD0 hD1 hD2 hD3 hD4 hMass'
  obtain ⟨hEq,hN0,hN1,hN2,hN3,hN4,hOwner⟩ := hProf
  have hNsum : (∑ g : Fin 5,N g) = ∑ i : Fin 5,(d i).val*M i := by
    simp only [Fin.sum_univ_succ]
    change N 0+(N 1+(N 2+(N 3+N 4)))=
      (d 0).val*M 0+((d 1).val*M 1+((d 2).val*M 2+((d 3).val*M 3+(d 4).val*M 4)))
    simpa only [N, show (finRotate 5).symm (0:Fin 5)=4 by decide,
      show (finRotate 5).symm (1:Fin 5)=0 by decide,show (finRotate 5).symm (2:Fin 5)=1 by decide,
      show (finRotate 5).symm (3:Fin 5)=2 by decide,show (finRotate 5).symm (4:Fin 5)=3 by decide,
      Nat.add_assoc] using hEq
  have hN03 (g : Fin 5) : N g=0∨N g=3 := by
    fin_cases g
    · change N 0=0∨N 0=3
      simpa only [N,show (finRotate 5).symm (0:Fin 5)=4 by decide] using hN0
    · change N 1=0∨N 1=3
      simpa only [N,show (finRotate 5).symm (1:Fin 5)=0 by decide] using hN1
    · change N 2=0∨N 2=3
      simpa only [N,show (finRotate 5).symm (2:Fin 5)=1 by decide] using hN2
    · change N 3=0∨N 3=3
      simpa only [N,show (finRotate 5).symm (3:Fin 5)=2 by decide] using hN3
    · change N 4=0∨N 4=3
      simpa only [N,show (finRotate 5).symm (4:Fin 5)=3 by decide] using hN4
  have hExists : ∃ i : Fin 5,(d i).val=1 ∧ M i=4 := by
    rcases hOwner with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  rcases h with ⟨_,hrow,hsize,_,_,_,_,_,_,_,hX⟩
  let W (i g : Fin 5) := (d i).val*A i g
  have htarget (g : Fin 5) : (∑ j : Fin n,j.val*groupedQuota0411 d A j g) =
      ∑ i : Fin 5,W i g := by
    classical
    unfold groupedQuota0411 W
    simp only [Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [eq_comm]
  have hDemand (g : Fin 5) : N g≤∑ i : Fin 5,W i g := by
    have hh := hX g
    dsimp at hh
    rw [htarget g] at hh
    unfold N
    omega
  have hTotal : (∑ g : Fin 5,∑ i : Fin 5,W i g) = ∑ g : Fin 5,N g := by
    simp only [←htarget]
    rw [grouped_weight_total0411 M d A hrow,hNsum]
  have hExact (g : Fin 5) : (∑ i : Fin 5,W i g)=N g := by
    by_contra hn
    have hlt : N g<∑ i : Fin 5,W i g := lt_of_le_of_ne (hDemand g) (Ne.symm hn)
    have hall : (∑ j : Fin 5,N j)<∑ j : Fin 5,∑ i : Fin 5,W i j :=
      Finset.sum_lt_sum (fun j _ => hDemand j) ⟨g, Finset.mem_univ _,hlt⟩
    omega
  have hPacket (i g : Fin 5) : W i g=0∨2≤W i g := by
    have hw := hW i
    have hs := hsize i g
    have hd01 : (d i).val=0∨(d i).val=1 := by omega
    rcases hd01 with hd|hd
    · left
      simp [W,hd]
    · unfold W
      rw [hd,one_mul]
      omega
  have hAll (i g : Fin 5) : W i g=0∨W i g=3 := by
    have hx0 := hPacket 0 g
    have hx1 := hPacket 1 g
    have hx2 := hPacket 2 g
    have hx3 := hPacket 3 g
    have hx4 := hPacket 4 g
    have hsum := hExact g
    have hn := hN03 g
    simp only [Fin.sum_univ_succ] at hsum
    change W 0 g+(W 1 g+(W 2 g+(W 3 g+W 4 g)))=N g at hsum
    have hN : W 0 g+W 1 g+W 2 g+W 3 g+W 4 g=0 ∨
        W 0 g+W 1 g+W 2 g+W 3 g+W 4 g=3 := by omega
    fin_cases i
    · change W 0 g=0∨W 0 g=3
      exact m4_target_packet0853 (W 0 g) (W 1 g) (W 2 g) (W 3 g) (W 4 g) hx0 hx1 hx2 hx3 hx4 hN
    · change W 1 g=0∨W 1 g=3
      exact m4_target_packet0853 (W 1 g) (W 0 g) (W 2 g) (W 3 g) (W 4 g) hx1 hx0 hx2 hx3 hx4 (by omega)
    · change W 2 g=0∨W 2 g=3
      exact m4_target_packet0853 (W 2 g) (W 0 g) (W 1 g) (W 3 g) (W 4 g) hx2 hx0 hx1 hx3 hx4 (by omega)
    · change W 3 g=0∨W 3 g=3
      exact m4_target_packet0853 (W 3 g) (W 0 g) (W 1 g) (W 2 g) (W 4 g) hx3 hx0 hx1 hx2 hx4 (by omega)
    · change W 4 g=0∨W 4 g=3
      exact m4_target_packet0853 (W 4 g) (W 0 g) (W 1 g) (W 2 g) (W 3 g) hx4 hx0 hx1 hx2 hx3 (by omega)
  obtain ⟨i,hd,hm⟩ := hExists
  have hrowW : (∑ g : Fin 5,W i g)=4 := by
    simp only [W,hd,one_mul,hrow,hm]
  have h0 := hAll i 0
  have h1 := hAll i 1
  have h2 := hAll i 2
  have h3 := hAll i 3
  have h4 := hAll i 4
  simp only [Fin.sum_univ_succ] at hrowW
  change W i 0+(W i 1+(W i 2+(W i 3+W i 4)))=4 at hrowW
  omega

#print axioms five_8_12_no_grouped_compact0853
end RectangularH3.Backwards107
