import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private def odd6u2159 (i : Fin 6) : ℕ :=
  if i.val=0 then 0 else 1
private def odd6d2159 (i : Fin 6) : Fin 2 :=
  (#[0,1,1,1,1,0] : Array (Fin 2))[i.val]!

private theorem odd6u_bound2159 : ∀ i,odd6u2159 i≤1 := by decide +kernel
private theorem odd6u_sum2159 : (∑ i,odd6u2159 i)=5 := by decide +kernel
private theorem odd6d_exact2159 : ∀ i,
    (odd6d2159 i).val=odd6u2159 i+odd6u2159 (finRotate 6 i)-1 := by decide +kernel
private theorem odd6prev2159 : ∀ g : Fin 6, 1≤odd6u2159 g+odd6u2159 ((finRotate 6).symm g) := by decide +kernel
private theorem odd6case2159 : ∀ g : Fin 6,
    let i := (thirdRotate102 6).symm g
    let U := odd6u2159 g
    let V := odd6u2159 ((finRotate 6).symm g)
    let D := (odd6d2159 i).val
    (U=0 ∧ V=1 ∧ D=1 ∧ odd6u2159 i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := by decide +kernel

private theorem odd6_signed_budget2159 (m U V D u : ℕ)
    (hs : (U=0 ∧ V=1 ∧ D=1 ∧ u=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1)) :
    ((m:ℤ)+1-U)*(6-(U:ℤ)-V) - (4*(m:ℤ)+5-U-V) ≤ (D:ℤ)*((m:ℤ)+u) := by
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num
    ring_nf
    omega
  · norm_num
    have hu : (0:ℤ) ≤ u := by positivity
    linarith
  · norm_num
    have hh : (0:ℤ)≤(D:ℤ)*((m:ℤ)+u) := by positivity
    linarith

theorem grid_6_odd_short_shift2159 {m : ℕ} (hm : 5≤m) :
    GridSpan 6 (2*m+1) (2*m+6) (6*m+5) := by
  let u := odd6u2159
  let M (i : Fin 6) := m+u i
  let d := odd6d2159
  let w (j : Fin 2) := j.val
  have hu : ∀ i,u i≤1 := odd6u_bound2159
  have hur : (∑ i,u i)=5 := odd6u_sum2159
  have hR : (∑ i,M i)=6*m+5 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hur]
    rfl
  apply grid_of_outer_shift_budget2033 (by decide : 4≤6) M hR d w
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
    have hp := hu ((finRotate 6).symm g)
    dsimp [M]
    omega
  · intro g
    have hh := odd6prev2159 g
    change 1≤u g+u ((finRotate 6).symm g) at hh
    dsimp [M]
    omega
  · intro i
    have h := odd6d_exact2159 i
    change (d i).val=(m+u i)+(m+u (finRotate 6 i))-(2*m+1)
    change (d i).val=u i+u (finRotate 6 i)-1 at h
    omega
  · intro g j
    have hg := hu g
    have hp := hu ((finRotate 6).symm g)
    have hj := j.isLt
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 6).symm g
    let t := 2*m+6-(M g+M ((finRotate 6).symm g))
    change ((d i).val+1)*((M i+t-1)/t)≤2*m+1-M g
    have ht : 4≤t := by
      have hg := hu g
      have hp := hu ((finRotate 6).symm g)
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<4) ht hMi
    have hmul := Nat.mul_le_mul (show (d i).val+1≤2 by have := (d i).isLt; omega) hc
    have hcap : m≤2*m+1-M g := by have hg:=hu g; dsimp [M]; omega
    refine hmul.trans ?_
    exact (show 2*((m+1+4-1 )/4)≤m by omega).trans hcap
  · intro g
    let i := (thirdRotate102 6).symm g
    let U := u g
    let V := u ((finRotate 6).symm g)
    let D := (d i).val
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate 6).symm g)
    have hs : (U=0 ∧ V=1 ∧ D=1 ∧ u i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := odd6case2159 g
    change (((2*m+1-(m+U))*(2*m+6-((m+U)+(m+V))) : ℕ):ℤ) -
      (((6*m+5)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m+1 by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+6 by omega),
      Nat.cast_sub (show m+V≤6*m+5-(m+U) by omega),
      Nat.cast_sub (show m+U≤6*m+5 by omega)]
    push_cast
    have H := odd6_signed_budget2159 m U V D (u i) hs
    linarith only [H]

#print axioms grid_6_odd_short_shift2159
end RectangularH3.EarlyTransport46
