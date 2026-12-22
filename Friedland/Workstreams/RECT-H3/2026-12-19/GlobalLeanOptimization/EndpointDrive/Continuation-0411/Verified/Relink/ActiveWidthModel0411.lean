import EarlyActiveGate0338

namespace RectangularH3.Backwards107
open scoped BigOperators Nat
open EarlyTransport46

/-- On the odd seven-cycle the adjacent owner sums determine every
owner count, without an additional existential choice. -/
def widthOwner0411 (d : Fin 7→ℕ) (i : Fin 7) : ℕ :=
  (55+d i+d (i+2)+d (i+4)+d (i+6)-
    (d (i+1)+d (i+3)+d (i+5)))/2

/-- A necessary edge test. Dropping the slot inequality only enlarges the
graph, so impossibility of matching in this graph suffices. -/
def widthEdge0411 (d : Fin 7→ℕ) (i g : Fin 7) : Bool :=
  let M := widthOwner0411 d
  let t := 64-(M g+M ((finRotate 7).symm g))
  decide (i≠g ∧ finRotate 7 i≠g ∧
    2*d i+1≤t ∧
    (55-M g)*t≤199-M g-M ((finRotate 7).symm g)+d i*M i)

theorem active_75564_forces_match0411 (h : activePermutationHit0338 7 55 64) :
    ∃ d : Fin 7→ℕ, ∃ ρ : Fin 7 ≃ Fin 7,
      (∀ i,d i≤4) ∧ (∑ i,d i)=13 ∧
      ∀ g,widthEdge0411 d (ρ.symm g) g=true := by
  have hR0 : expected 7 55 64=199 := by decide +kernel
  obtain ⟨M,ρ,hR,hleg,hpacket,hM,hct,hfull,hs,hslot,hx⟩ := h
  rw [hR0] at hR
  let d : Fin 7→ℕ := activeWidth0338 M 55
  have hpair (i : Fin 7) : M i+M (finRotate 7 i)=55+d i := by
    have h := hfull (finRotate 7 i)
    rw [Equiv.symm_apply_apply] at h
    change M i+M (finRotate 7 i)=55+(M i+M (finRotate 7 i)-55)
    omega
  have hD (i : Fin 7) : d i≤4 := by
    have h := hs (ρ i)
    rw [Equiv.symm_apply_apply] at h
    have hF := hfull (ρ i)
    change 2*d i+1≤64-(M (ρ i)+M ((finRotate 7).symm (ρ i))) at h
    omega
  have hp0 : M 0+M 1=55+d 0 := by simpa only [show finRotate 7 0=1 by decide] using hpair 0
  have hp1 : M 1+M 2=55+d 1 := by simpa only [show finRotate 7 1=2 by decide] using hpair 1
  have hp2 : M 2+M 3=55+d 2 := by simpa only [show finRotate 7 2=3 by decide] using hpair 2
  have hp3 : M 3+M 4=55+d 3 := by simpa only [show finRotate 7 3=4 by decide] using hpair 3
  have hp4 : M 4+M 5=55+d 4 := by simpa only [show finRotate 7 4=5 by decide] using hpair 4
  have hp5 : M 5+M 6=55+d 5 := by simpa only [show finRotate 7 5=6 by decide] using hpair 5
  have hp6 : M 6+M 0=55+d 6 := by simpa only [show finRotate 7 6=0 by decide] using hpair 6
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hR
  change M 0+(M 1+(M 2+(M 3+(M 4+(M 5+M 6)))))=199 at hR
  have hsum : (∑ i,d i)=13 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
        Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change d 0+(d 1+(d 2+(d 3+(d 4+(d 5+d 6)))))=13
    omega
  have hm0 : M 0=widthOwner0411 d 0 := by
    change M 0=(55+d 0+d 2+d 4+d 6-(d 1+d 3+d 5))/2
    omega
  have hm1 : M 1=widthOwner0411 d 1 := by
    change M 1=(55+d 1+d 3+d 5+d 0-(d 2+d 4+d 6))/2
    omega
  have hm2 : M 2=widthOwner0411 d 2 := by
    change M 2=(55+d 2+d 4+d 6+d 1-(d 3+d 5+d 0))/2
    omega
  have hm3 : M 3=widthOwner0411 d 3 := by
    change M 3=(55+d 3+d 5+d 0+d 2-(d 4+d 6+d 1))/2
    omega
  have hm4 : M 4=widthOwner0411 d 4 := by
    change M 4=(55+d 4+d 6+d 1+d 3-(d 5+d 0+d 2))/2
    omega
  have hm5 : M 5=widthOwner0411 d 5 := by
    change M 5=(55+d 5+d 0+d 2+d 4-(d 6+d 1+d 3))/2
    omega
  have hm6 : M 6=widthOwner0411 d 6 := by
    change M 6=(55+d 6+d 1+d 3+d 5-(d 0+d 2+d 4))/2
    omega
  have he : M=widthOwner0411 d := by
    funext i
    fin_cases i <;> assumption
  refine ⟨d,ρ,hD,hsum,?_⟩
  intro g
  have hl := hleg (ρ.symm g)
  rw [Equiv.apply_symm_apply] at hl
  have hh := hs g
  change 2*d (ρ.symm g)+1≤64-(M g+M ((finRotate 7).symm g)) at hh
  have hd := hx g
  change ((((55-M g)*(64-(M g+M ((finRotate 7).symm g)))) : ℕ):ℤ)-
    ((expected 7 55 64-M g-M ((finRotate 7).symm g):ℕ):ℤ) ≤
       ((d (ρ.symm g)*M (ρ.symm g):ℕ):ℤ) at hd
  rw [hR0] at hd
  have hn : (55-M g)*(64-(M g+M ((finRotate 7).symm g)))≤
      199-M g-M ((finRotate 7).symm g)+d (ρ.symm g)*M (ρ.symm g) := by omega
  unfold widthEdge0411
  apply decide_eq_true
  rw [←he]
  exact ⟨hl.1,hl.2,hh,hn⟩

#print axioms active_75564_forces_match0411
end RectangularH3.Backwards107
