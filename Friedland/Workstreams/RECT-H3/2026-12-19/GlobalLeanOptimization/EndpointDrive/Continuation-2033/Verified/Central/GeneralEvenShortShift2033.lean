import OuterShiftBudget2033
import ThirdFourFiniteDelivery102
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
private theorem short_rot_val2033 {a : ℕ} (ha : 7≤a) (i : Fin a) : (finRotate a i).val=(i.val+1)%a := by
  let _ : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]

theorem grid_even_short_shift2033 {a m : ℕ} (ha : 7≤a) (hm : 5≤m) :
    GridSpan a (2*m) (2*m+a-1) (a*m+(a+3)/4) := by
  let h := (a+3)/4
  let u (i : Fin a) := thirdFourBit102 a h i.val
  have ha0 : 0<a := by omega
  have hh0 : 1≤h := by dsimp [h]; omega
  have hh2 : 2*h<a := by dsimp [h]; omega
  have hh4 : a≤4*h := by dsimp [h]; omega
  have hrot (i : Fin a) : u (finRotate a i)=thirdFourBit102 a h (i.val+1) := by
    unfold u
    rw [short_rot_val2033 ha,third_four_bit_mod102 ha0]
  have hu : ∀ i,u i≤1 := fun i => by
    have hi := (third_four_bits_exact102 ha0 h i.val).1.2
    rw [Nat.div_eq_of_lt (show h<a by omega),Nat.zero_add] at hi
    exact hi
  have hpair (i : Fin a) : u i+u (finRotate a i)≤1 := by
    rw [hrot]
    have hi := (third_four_bits_exact102 ha0 h i.val).2.1.2
    rw [Nat.div_eq_of_lt hh2,Nat.zero_add] at hi
    exact hi
  have hfour' (i : Fin a) : 1≤u i+u (finRotate a i)+u (finRotate a (finRotate a i))+u (thirdRotate102 a i) := by
    have h2 (j : ℕ) : (((i.val+1)%a)+j)%a=(i.val+1+j)%a := Nat.mod_add_mod ..
    have hv2 : (finRotate a (finRotate a i)).val=(i.val+2)%a := by
      rw [short_rot_val2033 ha,short_rot_val2033 ha,h2]
    have hv3 : (thirdRotate102 a i).val=(i.val+3)%a := by
      simp only [thirdRotate102,Equiv.trans_apply]
      rw [short_rot_val2033 ha,hv2,Nat.mod_add_mod]
    rw [hrot]
    change 1≤thirdFourBit102 a h i.val+thirdFourBit102 a h (i.val+1)+thirdFourBit102 a h (finRotate a (finRotate a i)).val+thirdFourBit102 a h (thirdRotate102 a i).val
    rw [hv2,hv3,third_four_bit_mod102 ha0,third_four_bit_mod102 ha0]
    exact ((Nat.le_div_iff_mul_le ha0).2 (by simpa using hh4)).trans (third_four_bits_exact102 ha0 h i.val).2.2
  let M (i : Fin a) := m+u i
  let d (i : Fin a) : Fin 2 := ⟨u i+u (finRotate a i),by have := hpair i; omega⟩
  let w (j : Fin 2) := j.val
  have hur : (∑ i,u i)=h := by
    change (∑ g : Fin a,thirdFourBit102 a h g.val)=h
    rw [Fin.sum_univ_eq_sum_range (thirdFourBit102 a h) a]
    unfold thirdFourBit102
    rw [Finset.sum_range_tsub (f:=fun i => i*h/a) (fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) a]
    simp only [Nat.zero_mul,Nat.zero_div,Nat.sub_zero]
    rw [Nat.mul_comm,Nat.mul_div_cancel _ ha0]
  have hR : (∑ i,M i)=a*m+h := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hur]
    rfl
  have hprev (g : Fin a) : u g+u ((finRotate a).symm g)≤1 := by
    have hh := hpair ((finRotate a).symm g)
    rw [Equiv.apply_symm_apply] at hh
    omega
  have hfour (g : Fin a) : 1≤(d ((thirdRotate102 a).symm g)).val+u g+u ((finRotate a).symm g) := by
    let i := (thirdRotate102 a).symm g
    have hi : thirdRotate102 a i = g := Equiv.apply_symm_apply _ _
    have hi' : finRotate a (finRotate a i)=(finRotate a).symm g := by
      apply (finRotate a).injective
      rw [Equiv.apply_symm_apply]
      exact hi
    have hc := hfour' i
    rw [hi,hi'] at hc
    change 1≤u i+u (finRotate a i)+u g+u ((finRotate a).symm g)
    omega
  apply grid_of_outer_shift_budget2033 (by omega : 4≤a) M hR d w
  · intro i
    have hi := (d i).isLt
    change (d i).val+1≤m+u i
    omega
  · intro g
    have hg := hu g
    dsimp [M]
    omega
  · intro g
    have hg := hu g
    have hp := hu ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    dsimp [M]
    omega
  · intro i
    change u i+u (finRotate a i)=(m+u i)+(m+u (finRotate a i))-2*m
    omega
  · intro g j
    have hg := hu g
    have hp := hu ((finRotate a).symm g)
    have hj := j.isLt
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 a).symm g
    let t := 2*m+a-1-(M g+M ((finRotate a).symm g))
    change ((d i).val+1)*((M i+t-1)/t)≤2*m-M g
    have ht : 4≤t := by
      have hg := hu g
      have hp := hu ((finRotate a).symm g)
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<4) ht hMi
    have hmul := Nat.mul_le_mul (show (d i).val+1≤2 by have := (d i).isLt; omega) hc
    have hcap : m-1≤2*m-M g := by have hg:=hu g; dsimp [M]; omega
    refine hmul.trans ?_
    exact (show 2*((m+1+4-1)/4)≤m-1 by omega).trans hcap
  · intro g
    let i := (thirdRotate102 a).symm g
    let U := u g
    let V := u ((finRotate a).symm g)
    let D := (d i).val
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate a).symm g)
    have hUV : U+V≤1 := hprev g
    have hf : 1≤D+U+V := hfour g
    have ham : 7*m≤a*m := Nat.mul_le_mul_right m ha
    change (((2*m-(m+U))*(2*m+a-1-((m+U)+(m+V))) : ℕ):ℤ) -
      (((a*m+h)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+a-1 by omega),
      Nat.cast_sub (show 1≤2*m+a by omega),
      Nat.cast_sub (show m+V≤a*m+h-(m+U) by omega),
      Nat.cast_sub (show m+U≤a*m+h by omega)]
    push_cast
    have hcast : 1-(U:ℤ)-V≤(D:ℤ) := by omega
    have hp := mul_le_mul_of_nonneg_left hcast (show (0:ℤ)≤m by positivity)
    have hterm : (0:ℤ)≤(U:ℤ)*((a:ℤ)-1-U-V) := mul_nonneg (by positivity) (by omega)
    have hhUV : (U:ℤ)+V≤h := by omega
    have hmon : (m:ℤ)*(D:ℤ)≤(D:ℤ)*((m:ℤ)+(u i:ℤ)) := by
      have hh := mul_le_mul_of_nonneg_left (show (m:ℤ)≤(m:ℤ)+(u i:ℤ) by omega)
        (show (0:ℤ)≤D by positivity)
      simpa only [mul_comm (D:ℤ) (m:ℤ)] using hh
    nlinarith only [hp,hterm,hmon,hhUV]
#print axioms grid_even_short_shift2033
end RectangularH3.EarlyTransport46
