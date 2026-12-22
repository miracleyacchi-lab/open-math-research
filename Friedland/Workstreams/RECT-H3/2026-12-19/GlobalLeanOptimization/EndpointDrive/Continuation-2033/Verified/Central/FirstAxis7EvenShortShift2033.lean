import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private def shift7u2033 (i : Fin 7) : ℕ :=
  if i.val=3 ∨ i.val=6 then 1 else 0
private def shift7d2033 (i : Fin 7) : Fin 2 :=
  (#[0,0,1,1,0,1,1] : Array (Fin 2))[i.val]!

private theorem shift7u_bound2033 : ∀ i,shift7u2033 i≤1 := by decide +kernel
private theorem shift7u_sum2033 : (∑ i,shift7u2033 i)=2 := by decide +kernel
private theorem shift7d_exact2033 : ∀ i,
    (shift7d2033 i).val=shift7u2033 i+shift7u2033 (finRotate 7 i) := by decide +kernel
private theorem shift7four2033 : ∀ g : Fin 7,
    1≤(shift7d2033 ((thirdRotate102 7).symm g)).val + shift7u2033 g +
      shift7u2033 ((finRotate 7).symm g) := by decide +kernel

theorem grid_7_even_short_shift2033 {m : ℕ} (hm : 5≤m) :
    GridSpan 7 (2*m) (2*m+6) (7*m+2) := by
  let u := shift7u2033
  let M (i : Fin 7) := m+u i
  let d := shift7d2033
  let w (j : Fin 2) := j.val
  have hu : ∀ i,u i≤1 := shift7u_bound2033
  have hur : (∑ i,u i)=2 := shift7u_sum2033
  have hR : (∑ i,M i)=7*m+2 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hur]
    rfl
  apply grid_of_outer_shift_budget2033 (by decide : 4≤7) M hR d w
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
    have hp := hu ((finRotate 7).symm g)
    dsimp [M]
    omega
  · intro g
    dsimp [M]
    omega
  · intro i
    have h := shift7d_exact2033 i
    change (d i).val=(m+u i)+(m+u (finRotate 7 i))-2*m
    change (d i).val=u i+u (finRotate 7 i) at h
    omega
  · intro g j
    have hg := hu g
    have hp := hu ((finRotate 7).symm g)
    have hj := j.isLt
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 7).symm g
    let t := 2*m+6-(M g+M ((finRotate 7).symm g))
    change ((d i).val+1)*((M i+t-1)/t)≤2*m-M g
    have ht : 4≤t := by
      have hg := hu g
      have hp := hu ((finRotate 7).symm g)
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<4) ht hMi
    have hmul := Nat.mul_le_mul (show (d i).val+1≤2 by have := (d i).isLt; omega) hc
    have hcap : m-1≤2*m-M g := by have hg:=hu g; dsimp [M]; omega
    refine hmul.trans ?_
    exact (show 2*((m+1+4-1)/4)≤m-1 by omega).trans hcap
  · intro g
    let i := (thirdRotate102 7).symm g
    let U := u g
    let V := u ((finRotate 7).symm g)
    let D := (d i).val
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate 7).symm g)
    have hfour : 1≤D+U+V := shift7four2033 g
    change (((2*m-(m+U))*(2*m+6-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+2)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+6 by omega),
      Nat.cast_sub (show m+V≤7*m+2-(m+U) by omega),
      Nat.cast_sub (show m+U≤7*m+2 by omega)]
    push_cast
    have hUV : (U:ℤ)+V≤2 := by omega
    have hcast : 1-(U:ℤ)-V≤(D:ℤ) := by omega
    have hp := mul_le_mul_of_nonneg_left hcast (show (0:ℤ)≤m by positivity)
    have hterm : (0:ℤ)≤(U:ℤ)*(6-U-V) := by
      exact mul_nonneg (by positivity) (by omega)
    have hmon : (m:ℤ)*(D:ℤ)≤(D:ℤ)*((m:ℤ)+(u i:ℤ)) := by
      have hh := mul_le_mul_of_nonneg_left (show (m:ℤ)≤(m:ℤ)+(u i:ℤ) by omega)
        (show (0:ℤ)≤D by positivity)
      simpa only [mul_comm (D:ℤ) (m:ℤ)] using hh
    nlinarith only [hp,hterm,hmon,hUV]

#print axioms grid_7_even_short_shift2033
end RectangularH3.EarlyTransport46
