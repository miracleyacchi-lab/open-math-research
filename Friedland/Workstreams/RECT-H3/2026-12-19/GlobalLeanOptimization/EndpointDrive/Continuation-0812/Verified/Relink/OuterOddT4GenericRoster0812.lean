import OuterOddT4ShapeGeneric0812
import OuterOddT4Quota0143
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

theorem qsum_generic0711 {h m : ℕ} (hh:12≤h) (hm:100*h≤m) (j:Fin 2) :
    (∑ g,Q h m j g)=if j.val=0 then h*(m+1) else (h+1)*(m+2) := by
  fin_cases j
  · simp only [Q,if_true]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 6≤m by omega)]
    ring
  · simp only [Q,one_ne_zero,if_false]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 4≤m by omega), Nat.cast_sub (show 8*h≤m+2 by omega)]
    ring


theorem odd_t4_x_nat_generic0711 {h m u v q0 q1 : Nat}
    (ha : 12≤h) (hm : 100*h≤m)
    (hu : u≤3) (hv : v≤3)
    (hc : (u+v=2 ∧ q0=6 ∧ q1=m-4) ∨
          (u+v=4 ∧ 1≤u ∧ ((q0=h ∧ q1=m+2-8*h) ∨ (q0=m-6 ∧ q1=14)))) :
    (2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))) ≤
      q0+3*q1+((h+h+1)*m+3*h+2-(m+u)-(m+v)) := by
  have hbig : 25*m≤(h+h+1)*m := Nat.mul_le_mul_right m (by omega)
  have hmul : (h+h+1)*m = 2*h*m+m := by ring
  have hrem : (h+h+1)*m+3*h+2 ≥ (m+u)+(m+v) := by omega
  rcases hc with ⟨hp,rfl,rfl⟩ | ⟨hp,hu',hq⟩
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h+2 := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h+2) (show 2*m+1-(m+u)≤m+1 by omega)
    apply hk.trans
    have hf : (m+1)*(2*h+2)=2*h*m+2*m+2*h+2 := by ring
    rw [hf]
    omega
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h) (show 2*m+1-(m+u)≤m by omega)
    apply hk.trans
    have hf : m*(2*h)=2*h*m := by ring
    rw [hf]
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega


theorem outer_odd_t4_roster_generic0711 {h m : ℕ} (hle:12≤h)(hm:100*h≤m) :
    Nonempty (PureNumericRoster1858 (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2)) := by
  classical
  obtain ⟨hY,hW,hPrev,hSum,hClass⟩ := shape_generic0711 hle
  let M (i : Fin (A h)) := m+Y h i
  have hAr : A h=h+h+1 := rfl
  have hR : (∑ i,M i)=A h*m+3*h+2 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hSum]
    rfl
  have hw (j:Fin 2): w j≤3 := by have := j.isLt; dsimp [w]; omega
  have wn (j:Fin 2): h≤n h j ∧ n h j≤h+1 := by unfold n; split_ifs <;> omega
  have hQ (j:Fin 2)(g:Fin (A h)) : Q h m j g≤m := by
    unfold Q recv
    split_ifs <;> omega
  have hQmin (j:Fin 2)(g:Fin (A h)) : 2*(2*(w j+1)-1)≤Q h m j g := by
    fin_cases j <;> norm_num [Q,w,recv] <;> split_ifs <;> omega
  have hQtot (j:Fin 2): 12*m≤∑ g,Q h m j g := by
    rw [qsum_generic0711 hle hm]
    split_ifs
    · exact (Nat.mul_le_mul_right m hle).trans (Nat.mul_le_mul_left h (by omega))
    · exact (Nat.mul_le_mul_right m (by omega : 12≤h+1)).trans (Nat.mul_le_mul_left (h+1) (by omega))
  have hBal (j:Fin 2) :
      (∑ i : Fin (n h j), M ((classEquiv_generic0711 h hle j i).val))=∑ g,Q h m j g := by
    calc
      _ = ∑ i : {g : Fin (A h) // D h g = j}, M i.val :=
        Fintype.sum_equiv (classEquiv_generic0711 h hle j) _ _ (fun _=>rfl)
      _ = _ := by
        simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,(hClass j).1,(hClass j).2,qsum_generic0711 hle hm]
        fin_cases j <;> norm_num [n] <;> ring
  have hp0 (g:Fin (A h)) : Y h g + Y h ((finRotate (A h)).symm g) = 2 ∨
      (Y h g + Y h ((finRotate (A h)).symm g) = 4 ∧ 1≤Y h g) := by
    have hhg := hPrev g
    dsimp only at hhg
    split_ifs at hhg
    · exact Or.inl hhg
    · exact Or.inr hhg
  have hT (g:Fin (A h)) : A h-1≤2*m+A h+3-(M g+M ((finRotate (A h)).symm g)) := by
    rcases hp0 g with hx|⟨hx,_⟩ <;> dsimp only [M] <;> omega
  have hPair (g:Fin (A h)) : 2*m+1≤M g+M ((finRotate (A h)).symm g) := by
    rcases hp0 g with hx|⟨hx,_⟩ <;> dsimp only [M] <;> omega
  refine ⟨⟨by omega,2,M,hR,D h,Q h m,n h,w,fun _=>m+3,fun _=>m,
    classEquiv_generic0711 h hle,?_,?_,?_,hQ,hBal,?_,hQmin,?_,?_,?_,?_,hPair,?_,?_,?_,?_⟩⟩
  · intro j;have := (wn j).1;omega
  · intro j;have := (wn j).2;omega
  · intro j i;have := hY (classEquiv_generic0711 h hle j i).val;dsimp only [M];omega
  · intro j i
    have hn := wn j
    have hpos : 0<n h j := by omega
    have hd : (A h+n h j-1)/n h j < 6 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hw' := hw j
    have hk := Nat.mul_le_mul (show (A h+n h j-1)/n h j+1≤6 by omega) (show 2*(w j+1)-1≤7 by omega)
    dsimp only [M]
    omega
  · intro j
    have hn := wn j
    have hs := Nat.mul_le_mul (show A h+n h j-1≤3*h+1 by omega) (show 2*(w j+1)-1≤7 by have := hw j;omega)
    have hlin : (3*h+1)*7=21*h+7 := by ring
    rw [hlin] at hs
    have ht := hQtot j
    omega
  · intro j
    have hn := wn j
    have hs := Nat.mul_le_mul (show A h+n h j-1≤3*h+1 by omega) (show 2*(w j+1)-1≤7 by have := hw j;omega)
    have hlin : (3*h+1)*7=21*h+7 := by ring
    rw [hlin] at hs
    have ht := hQtot j
    omega
  · intro g;have := hY g;dsimp only [M];omega
  · intro g
    have ht:=hT g
    omega
  · intro i
    have he := hW i
    dsimp only [M]
    omega
  · intro g j
    have ht:=hT g
    have hw' := hw j
    omega
  · intro g
    let T := 2*m+A h+3-(M g+M ((finRotate (A h)).symm g))
    have ht : 24≤T := by have := hT g;omega
    have h0:=directFour_ceil_width102 (by decide : 0<24) ht (show Q h m 0 g≤m+1 from (hQ 0 g).trans (by omega))
    have h1:=directFour_ceil_width102 (by decide : 0<24) ht (show Q h m 1 g≤m+1 from (hQ 1 g).trans (by omega))
    have hg := hY g
    change (∑ j,(w j+1)*((Q h m j g+T-1)/T))≤2*m+1-M g
    rw [Fin.sum_univ_two]
    norm_num [w]
    dsimp only [M]
    omega
  · intro g
    let u := Y h g
    let v := Y h ((finRotate (A h)).symm g)
    have hu : u≤3 := hY g
    have hv : v≤3 := hY _
    have hcase : (u+v=2 ∧ Q h m 0 g=6 ∧ Q h m 1 g=m-4) ∨
      (u+v=4 ∧ 1≤u ∧ ((Q h m 0 g=h ∧ Q h m 1 g=m+2-8*h) ∨
        (Q h m 0 g=m-6 ∧ Q h m 1 g=14))) := by
      have hp := hPrev g
      dsimp only at hp
      by_cases hg : 1≤g.val ∧ g.val≤h
      · rw [if_pos hg] at hp
        have hn : g.val≠0 := by omega
        exact Or.inl ⟨hp,by simp [Q,recv,hn,hg.2],by simp [Q,recv,hn,hg.2]⟩
      · rw [if_neg hg] at hp
        refine Or.inr ⟨hp.1,hp.2,?_⟩
        by_cases hg0 : g.val=0
        · exact Or.inl ⟨by simp [Q,recv,hg0],by simp [Q,recv,hg0]⟩
        · have hn : ¬g.val≤h := by omega
          exact Or.inr ⟨by simp [Q,recv,hg0,hn],by simp [Q,recv,hg0,hn]⟩
    have hx := odd_t4_x_nat_generic0711 hle hm hu hv hcase
    rw [hR,Fin.sum_univ_two]
    norm_num [w]
    have hz : (((2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))):Nat):ℤ) ≤
      ((Q h m 0 g+3*Q h m 1 g+((h+h+1)*m+3*h+2-(m+u)-(m+v)):Nat):ℤ) := by exact_mod_cast hx
    push_cast at hz
    simpa only [u,v,M,hAr,finRotate_symm_apply] using hz

theorem outer_odd_t4_grid_generic0711 {h m : ℕ} (hle:12≤h)(hm:100*h≤m) :
    GridSpan (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2) :=
  grid_of_pure_numeric_roster1858 (outer_odd_t4_roster_generic0711 hle hm).some


#print axioms outer_odd_t4_roster_generic0711
#print axioms outer_odd_t4_grid_generic0711
end RectangularH3.EarlyTransport46.OuterOddT4
