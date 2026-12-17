import ThirdFourWord102
import ThirdFourSignedDelivery102

namespace RectangularH3.EarlyTransport46

/-- All uniform signed four-owner inequalities on the *actual periodic
balanced word*. The sender at i sends to full i+1 and partial i+3. -/
theorem third_four_actual_delivery102 {a b : Nat} (ha : 4≤a) (hb : 17≤b)
    (i : Nat) :
    let m := thirdFourM102 b
    let h := thirdFourH102 a b
    let M (j : Nat) : ℤ := (m : ℤ)+thirdFourBit102 a h j
    let K := (b : ℤ)-M (i+3)
    let e := (a : ℤ)+b+1-(M (i+2)+M (i+3))
    let d := M i+M (i+1)-(b : ℤ)
    let X := K*e-((thirdFourRank101 a b : ℤ)-M (i+2)-M (i+3))
    (a : ℤ)-1≤e ∧ 3≤e ∧ 1≤d ∧ d≤2 ∧ d≤K-1 ∧
      K<M i ∧ d-1≤M i-K ∧ X≤m*d ∧ max 0 X≤M i*d := by
  let m := thirdFourM102 b
  let h := thirdFourH102 a b
  let y := thirdFourY102 b
  let U := thirdFourBit102 a h
  let D : ℤ := 2*(m : ℤ)-b
  have ha0 : 0<a := by omega
  obtain ⟨hm,hah,hha,hmode⟩ := third_four_word_parity102 ha hb
  change 9≤m at hm
  change a*y≤4*h at hah
  change h<a at hha
  change (b=2*m ∧ y=3 ∧ 3≤h ∧ a≤2*h) ∨ (b+1=2*m ∧ y=1 ∧ 2*h<a) at hmode
  have hquot : h/a=0 := Nat.div_eq_of_lt hha
  have hbit (j : Nat) : U j≤1 := by
    have hj := (third_four_bits_exact102 ha0 h j).1.2
    change U j≤h/a+1 at hj
    omega
  have h4 : y≤ U i+U (i+1)+U (i+2)+U (i+3) := by
    have hyl : y≤4*h/a := (Nat.le_div_iff_mul_le ha0).mpr (by rwa [Nat.mul_comm])
    exact hyl.trans (third_four_bits_exact102 ha0 h i).2.2
  have hpair (j : Nat) : (2*h)/a≤U j+U (j+1) ∧ U j+U (j+1)≤(2*h)/a+1 :=
    (third_four_bits_exact102 ha0 h j).2.1
  have hInt : (D=0 ∧ (y:ℤ)=3 ∧ 3≤(h:ℤ)) ∨
      (D=1 ∧ (y:ℤ)=1 ∧ 0≤(h:ℤ) ∧ (U (i+2):ℤ)+U (i+3)≤1) := by
    rcases hmode with ⟨hb',hy,hh,_⟩ | ⟨hb',hy,hh⟩
    · left
      dsimp only [D]
      omega
    · right
      have hj := (hpair (i+2)).2
      have hd0 : (2*h)/a=0 := Nat.div_eq_of_lt hh
      rw [hd0,show i+2+1=i+3 by omega] at hj
      dsimp only [D]
      omega
  have hbits_d : 1≤D+(U i:ℤ)+U (i+1) ∧ D+(U i:ℤ)+U (i+1)≤2 := by
    rcases hmode with ⟨hb',_,_,hh⟩ | ⟨hb',_,hh⟩
    · have hL : 1≤(2*h)/a := (Nat.le_div_iff_mul_le ha0).mpr (by omega)
      have hU : (2*h)/a<2 := (Nat.div_lt_iff_lt_mul ha0).mpr (by omega)
      have hj := hpair i
      dsimp only [D]
      omega
    · have hd0 : (2*h)/a=0 := Nat.div_eq_of_lt hh
      have hj := hpair i
      dsimp only [D]
      omega
  have hE : (a : ℤ)-1≤D+(y:ℤ)+a-2-(U (i+2):ℤ)-U (i+3) := by
    have hu := hbit (i+2)
    have hv := hbit (i+3)
    rcases hInt with ⟨hh,hy,_⟩ | ⟨hh,hy,_,hp⟩ <;> omega
  have hbInt : ∀ j, 0≤(U j:ℤ) ∧ (U j:ℤ)≤1 := by
    intro j; have hh := hbit j; omega
  obtain ⟨he,_,hDK,hMS,hDiff,hX,hMx⟩ :=
    third_four_signed_delivery102 (a:=(a:ℤ)) (m:=(m:ℤ)) (D:=D) (y:=(y:ℤ)) (h:=(h:ℤ))
      (by omega) (by omega) (hbInt i) (hbInt (i+1)) (hbInt (i+2)) (hbInt (i+3))
      (by omega : (y:ℤ)≤(U i:ℤ)+U (i+1)+U (i+2)+U (i+3)) hInt
  let M (j : Nat) : ℤ := (m:ℤ)+U j
  have hK : (m:ℤ)-D-U (i+3)=(b:ℤ)-M (i+3) := by dsimp only [D,M]; ring
  have hE' : D+(y:ℤ)+a-2-U (i+2)-U (i+3) =
      (a:ℤ)+b+1-(M (i+2)+M (i+3)) := by
    rcases hmode with ⟨hb',hy,_,_⟩ | ⟨hb',hy,_⟩
    · dsimp only [D,M]; omega
    · dsimp only [D,M]; omega
  have hD' : D+(U i:ℤ)+U (i+1)=M i+M (i+1)-(b:ℤ) := by dsimp only [D,M]; ring
  have hX' : thirdFourDemand102 (a:ℤ) (m:ℤ) D (y:ℤ) (h:ℤ) (U (i+2):ℤ) (U (i+3):ℤ) =
      ((b:ℤ)-M (i+3))*((a:ℤ)+b+1-(M (i+2)+M (i+3))) -
        ((thirdFourRank101 a b : ℤ)-M (i+2)-M (i+3)) := by
    have hR : (thirdFourRank101 a b : ℤ)=(a:ℤ)*m+h := by
      exact_mod_cast third_four_rank_split102 a b
    unfold thirdFourDemand102
    rw [hK,hE',hR]
    dsimp only [M]
    ring
  rw [hE'] at he hE
  rw [hK,hD'] at hDK hDiff
  rw [hK] at hMS
  rw [hD'] at hbits_d
  rw [hX',hD'] at hX hMx
  exact ⟨hE,he,hbits_d.1,hbits_d.2,hDK,hMS,hDiff,hX,hMx⟩

#print axioms third_four_actual_delivery102
end RectangularH3.EarlyTransport46
