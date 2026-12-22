import OuterShiftBudget2033
import ThirdFourFiniteDelivery102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Only the width-one class is active, thanks to the exact adjacent
alternation.  Unlike a width-two bound this permits a=4 or a=6. -/
theorem grid_even_owner_two_alt0058 {h m : ℕ} (hh : 2≤h) (hm : 7≤m) :
    GridSpan (2*h) (2*m) (2*m+2*h) ((2*h)*m+h) := by
  let a := 2*h
  let u (i : Fin a) := thirdFourBit102 a h i.val
  have ha : 4≤a := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  let _ : NeZero a := ⟨Nat.ne_of_gt ha0⟩
  have hv (i : Fin a) : (finRotate a i).val=(i.val+1)%a := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]
  have hrot (i : Fin a) : u (finRotate a i)=thirdFourBit102 a h (i.val+1) := by
    unfold u
    rw [hv,third_four_bit_mod102 ha0]
  have hpair (i : Fin a) : u i+u (finRotate a i)=1 := by
    rw [hrot]
    change thirdFourBit102 a h i.val+thirdFourBit102 a h (i.val+1)=1
    have hi : (i.val*h)/a≤((i.val+1)*h)/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have hj : ((i.val+1)*h)/a≤((i.val+2)*h)/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have he : ((i.val+2)*h)/a=(i.val*h)/a+1 := by
      rw [Nat.add_mul, show 2*h=1*a by simp [a], Nat.add_mul_div_right _ _ ha0]
    unfold thirdFourBit102
    rw [show i.val+1+1=i.val+2 by omega]
    omega
  have hu (i : Fin a) : u i≤1 := by
    have h := hpair i
    omega
  have hprev (g : Fin a) : u g+u ((finRotate a).symm g)=1 := by
    have hp := hpair ((finRotate a).symm g)
    rw [Equiv.apply_symm_apply] at hp
    omega
  let M (i : Fin a) := m+u i
  let d (_ : Fin a) : Fin 1 := 0
  let w (_ : Fin 1) := 1
  have hur : (∑ i,u i)=h := by
    change (∑ g : Fin a,thirdFourBit102 a h g.val)=h
    rw [Fin.sum_univ_eq_sum_range (thirdFourBit102 a h) a]
    unfold thirdFourBit102
    rw [Finset.sum_range_tsub (f:=fun i => i*h/a) (fun i j hij =>
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) a]
    simp only [Nat.zero_mul,Nat.zero_div,Nat.sub_zero]
    rw [Nat.mul_comm,Nat.mul_div_cancel _ ha0]
  have hR : (∑ i,M i)=a*m+h := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hur]
    rfl
  change GridSpan a (2*m) (2*m+a) (a*m+h)
  apply grid_of_outer_shift_budget2033 ha M hR d w
  · intro i
    dsimp [w,M]
    omega
  · intro g
    have hg := hu g
    dsimp [M]
    omega
  · intro g
    have hg := hprev g
    dsimp [M]
    omega
  · intro g
    dsimp [M]
    omega
  · intro i
    have hi := hpair i
    dsimp [w,M]
    omega
  · intro g j
    have hp := hprev g
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 a).symm g
    let t := 2*m+a-(M g+M ((finRotate a).symm g))
    change 2*((M i+t-1)/t)≤2*m-M g
    have ht : 3≤t := by
      have hg := hprev g
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<3) ht hMi
    have hmul := Nat.mul_le_mul_left 2 hc
    have hcap : m-1≤2*m-M g := by have hg:=hu g; dsimp [M]; omega
    exact hmul.trans ((show 2*((m+1+3-1)/3)≤m-1 by omega).trans hcap)
  · intro g
    let i := (thirdRotate102 a).symm g
    let U := u g
    let V := u ((finRotate a).symm g)
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate a).symm g)
    have hUV : U+V=1 := hprev g
    have ham : 4*m≤a*m := Nat.mul_le_mul_right m ha
    change (((2*m-(m+U))*(2*m+a-((m+U)+(m+V))) : ℕ):ℤ) -
      (((a*m+h)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((1*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+a by omega),
      Nat.cast_sub (show m+V≤a*m+h-(m+U) by omega),
      Nat.cast_sub (show m+U≤a*m+h by omega)]
    push_cast
    have hterm : (0:ℤ)≤(U:ℤ)*((a:ℤ)-U-V) := mul_nonneg (by positivity) (by omega)
    have hc : (U:ℤ)+V=1 := by exact_mod_cast hUV
    have hn : (0:ℤ)≤(u i:ℤ) := by positivity
    have hhZ : (1:ℤ)≤h := by omega
    nlinarith only [hterm,hc,hn,hhZ,congrArg (fun x : ℤ => (m:ℤ)*x) hc]

#print axioms grid_even_owner_two_alt0058
end RectangularH3.EarlyTransport46
