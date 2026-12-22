import OuterOddT4LowAxisBudget0258
import OuterOddT4SymbolicShape0258
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

theorem outer_odd_t4_low_axis_roster0258 {h m : ℕ} (hle:4≤h)(hm:14*h+12≤m) :
    Nonempty (PureNumericRoster1858 (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2)) := by
  classical
  obtain ⟨hY,hW,hPrev,hSum,hClass⟩ := outer_odd_t4_shape_symbolic0258 (by omega : 1≤h)
  let M (i : Fin (A h)) := m+Y h i
  have hAr : A h=h+h+1 := rfl
  have hR : (∑ i,M i)=A h*m+3*h+2 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hSum]
    rfl
  have hw (j:Fin 2): w j≤3 := by have := j.isLt; dsimp [w]; omega
  have wn (j:Fin 2): h≤n h j ∧ n h j≤h+1 := by unfold n; split_ifs <;> omega
  have hQ (j:Fin 2)(g:Fin (A h)) : (Qsmall0258 h m hle) j g≤m :=
    (qsmall_bounds0258 hle hm j g).1
  have hQmin (j:Fin 2)(g:Fin (A h)) : 2*(2*(w j+1)-1)≤(Qsmall0258 h m hle) j g :=
    (qsmall_bounds0258 hle hm j g).2
  have hHall (j : Fin 2) :
      (A h+n h j-1)*(2*(w j+1)-1)+(3*m+6)≤∑ g,(Qsmall0258 h m hle) j g := by
    rw [qsums_small0258 hle hm]
    fin_cases j
    · have hd0 : (A h+h-1)*3=9*h := by
        unfold A
        rw [show h+h+1+h-1=3*h by omega]
        omega
      have h4 : 4*m≤h*m := Nat.mul_le_mul_right m hle
      have hmul : h*(m+1)=h*m+h := by ring
      change (A h+h-1)*3+(3*m+6)≤h*(m+1)
      rw [hd0,hmul]
      omega
    · have hd1 : (A h+(h+1)-1)*7=21*h+7 := by
        unfold A
        rw [show h+h+1+(h+1)-1=3*h+1 by omega]
        omega
      have h5 : 5*m≤(h+1)*m := Nat.mul_le_mul_right m (by omega)
      have hmul : (h+1)*(m+2)=(h+1)*m+2*(h+1) := by ring
      change (A h+(h+1)-1)*7+(3*m+6)≤(h+1)*(m+2)
      rw [hd1,hmul]
      omega
  have hBal (j:Fin 2) :
      (∑ i : Fin (n h j), M ((classEquivSymbolic0258 h (by omega : 1≤h) j i).val))=∑ g,(Qsmall0258 h m hle) j g := by
    calc
      _ = ∑ i : {g : Fin (A h) // D h g = j}, M i.val :=
        Fintype.sum_equiv (classEquivSymbolic0258 h (by omega : 1≤h) j) _ _ (fun _=>rfl)
      _ = _ := by
        simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,(hClass j).1,(hClass j).2,qsums_small0258 hle hm]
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
  refine ⟨⟨by omega,2,M,hR,D h,(Qsmall0258 h m hle),n h,w,fun _=>m+3,fun _=>m,
    classEquivSymbolic0258 h (by omega : 1≤h),?_,?_,?_,hQ,hBal,?_,hQmin,?_,?_,?_,?_,hPair,?_,?_,?_,?_⟩⟩
  · intro j;have := (wn j).1;omega
  · intro j;have := (wn j).2;unfold A;omega
  · intro j i;have := hY (classEquivSymbolic0258 h (by omega : 1≤h) j i).val;dsimp only [M];omega
  · intro j i
    have hn := wn j
    have hpos : 0<n h j := by omega
    have hd : (A h+n h j-1)/n h j < 4 := (Nat.div_lt_iff_lt_mul hpos).mpr (by unfold A; omega)
    have hw' := hw j
    have hk := Nat.mul_le_mul (show (A h+n h j-1)/n h j+1≤4 by omega) (show 2*(w j+1)-1≤7 by omega)
    dsimp only [M]
    omega
  · intro j
    have ht := hHall j
    omega
  · intro j
    have ht := hHall j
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
    have ht : 8≤T := by have := hT g;omega
    have h0:=directFour_ceil_width102 (by decide : 0<8) ht (show (Qsmall0258 h m hle) 0 g≤m+1 from (hQ 0 g).trans (by omega))
    have h1:=directFour_ceil_width102 (by decide : 0<8) ht (show (Qsmall0258 h m hle) 1 g≤m+1 from (hQ 1 g).trans (by omega))
    have hg := hY g
    change (∑ j,(w j+1)*(((Qsmall0258 h m hle) j g+T-1)/T))≤2*m+1-M g
    rw [Fin.sum_univ_two]
    norm_num [w]
    dsimp only [M]
    omega
  · intro g
    let u := Y h g
    let v := Y h ((finRotate (A h)).symm g)
    have hu : u≤3 := hY g
    have hv : v≤3 := hY _
    have hcase : (u+v=2 ∧ (Qsmall0258 h m hle) 0 g=6 ∧ (Qsmall0258 h m hle) 1 g=m-2) ∨
      (u+v=4 ∧ 1≤u ∧ ((h≤(Qsmall0258 h m hle) 0 g ∧ (Qsmall0258 h m hle) 1 g=m+2-10*h) ∨
        (m-8≤(Qsmall0258 h m hle) 0 g ∧ (Qsmall0258 h m hle) 1 g=14))) := by
      have hp := hPrev g
      dsimp only at hp
      by_cases hg : 1≤g.val ∧ g.val≤h
      · rw [if_pos hg] at hp
        have hn : g.val≠0 := by omega
        refine Or.inl ⟨hp,?_,?_⟩
        · rw [qsmall_zero_eval0258];simp [hn,hg.2]
        · change recv h (m+2-10*h) (m-2) 14 g=m-2
          simp [recv,hn,hg.2]
      · rw [if_neg hg] at hp
        refine Or.inr ⟨hp.1,hp.2,?_⟩
        by_cases hg0 : g.val=0
        · refine Or.inl ⟨?_,?_⟩
          · rw [qsmall_zero_eval0258,if_pos hg0];omega
          · change recv h (m+2-10*h) (m-2) 14 g=m+2-10*h
            simp [recv,hg0]
        · have hn : ¬g.val≤h := by omega
          refine Or.inr ⟨?_,?_⟩
          · rw [qsmall_zero_eval0258,if_neg hg0,if_neg hn]
            unfold extra0258
            split_ifs <;> omega
          · change recv h (m+2-10*h) (m-2) 14 g=14
            simp [recv,hg0,hn]
    have hx := odd_t4_x_nat_small0258 hle hm hu hv hcase
    rw [hR,Fin.sum_univ_two]
    norm_num [w]
    have hz : (((2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))):Nat):ℤ) ≤
      (((Qsmall0258 h m hle) 0 g+3*(Qsmall0258 h m hle) 1 g+((h+h+1)*m+3*h+2-(m+u)-(m+v)):Nat):ℤ) := by exact_mod_cast hx
    push_cast at hz
    simpa only [u,v,M,hAr,finRotate_symm_apply] using hz

theorem outer_odd_t4_low_axis_grid0258 {h m : ℕ} (hle:4≤h)(hm:14*h+12≤m) :
    GridSpan (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2) :=
  grid_of_pure_numeric_roster1858 (outer_odd_t4_low_axis_roster0258 hle hm).some

#print axioms outer_odd_t4_low_axis_roster0258
#print axioms outer_odd_t4_low_axis_grid0258
end RectangularH3.EarlyTransport46.OuterOddT4
