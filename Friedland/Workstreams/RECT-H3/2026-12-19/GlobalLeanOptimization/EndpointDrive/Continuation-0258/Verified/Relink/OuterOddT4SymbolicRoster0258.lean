import OuterOddT4SymbolicBudget0258
import OuterOddT4SymbolicShape0258
namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

theorem outer_odd_t4_symbolic_roster0258 {h m : ℕ} (hle:8≤h)(hm:10*h+12≤m) :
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
  have hQ (j:Fin 2)(g:Fin (A h)) : Q h m j g≤m := by
    unfold Q recv
    split_ifs <;> omega
  have hQmin (j:Fin 2)(g:Fin (A h)) : 2*(2*(w j+1)-1)≤Q h m j g := by
    fin_cases j <;> norm_num [Q,w,recv] <;> split_ifs <;> omega
  have hQtot (j:Fin 2): 8*m≤∑ g,Q h m j g := by
    rw [qsum_symbolic0258 hm]
    split_ifs
    · exact (Nat.mul_le_mul_right m hle).trans (Nat.mul_le_mul_left h (by omega))
    · exact (Nat.mul_le_mul_right m (by omega : 8≤h+1)).trans (Nat.mul_le_mul_left (h+1) (by omega))
  have hBal (j:Fin 2) :
      (∑ i : Fin (n h j), M ((classEquivSymbolic0258 h (by omega : 1≤h) j i).val))=∑ g,Q h m j g := by
    calc
      _ = ∑ i : {g : Fin (A h) // D h g = j}, M i.val :=
        Fintype.sum_equiv (classEquivSymbolic0258 h (by omega : 1≤h) j) _ _ (fun _=>rfl)
      _ = _ := by
        simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,(hClass j).1,(hClass j).2,qsum_symbolic0258 hm]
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
    have hn := wn j
    have hs := Nat.mul_le_mul (show A h+n h j-1≤3*h+1 by unfold A; omega) (show 2*(w j+1)-1≤7 by have := hw j;omega)
    have ht := hQtot j
    omega
  · intro j
    have hn := wn j
    have hs := Nat.mul_le_mul (show A h+n h j-1≤3*h+1 by unfold A; omega) (show 2*(w j+1)-1≤7 by have := hw j;omega)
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
    have ht : 16≤T := by have := hT g;omega
    have h0:=directFour_ceil_width102 (by decide : 0<16) ht (show Q h m 0 g≤m+1 from (hQ 0 g).trans (by omega))
    have h1:=directFour_ceil_width102 (by decide : 0<16) ht (show Q h m 1 g≤m+1 from (hQ 1 g).trans (by omega))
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
    have hx := odd_t4_x_nat_symbolic0258 hle hm hu hv hcase
    rw [hR,Fin.sum_univ_two]
    norm_num [w]
    have hz : (((2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))):Nat):ℤ) ≤
      ((Q h m 0 g+3*Q h m 1 g+((h+h+1)*m+3*h+2-(m+u)-(m+v)):Nat):ℤ) := by exact_mod_cast hx
    push_cast at hz
    simpa only [u,v,M,hAr,finRotate_symm_apply] using hz

theorem outer_odd_t4_symbolic_grid0258 {h m : ℕ} (hle:8≤h)(hm:10*h+12≤m) :
    GridSpan (A h) (2*m+1) (2*m+A h+3) (A h*m+3*h+2) :=
  grid_of_pure_numeric_roster1858 (outer_odd_t4_symbolic_roster0258 hle hm).some

#print axioms outer_odd_t4_symbolic_roster0258
#print axioms outer_odd_t4_symbolic_grid0258
end RectangularH3.EarlyTransport46.OuterOddT4
