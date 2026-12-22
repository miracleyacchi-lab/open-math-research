import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private def odd7u2033 (i : Fin 7) : ℕ :=
  if i.val=0 then 0 else 1
private def odd7d2033 (i : Fin 7) : Fin 2 :=
  (#[0,1,1,1,1,1,0] : Array (Fin 2))[i.val]!

private theorem odd7u_bound2033 : ∀ i,odd7u2033 i≤1 := by decide +kernel
private theorem odd7u_sum2033 : (∑ i,odd7u2033 i)=6 := by decide +kernel
private theorem odd7d_exact2033 : ∀ i,
    (odd7d2033 i).val=odd7u2033 i+odd7u2033 (finRotate 7 i)-1 := by decide +kernel
private theorem odd7prev2113 : ∀ g : Fin 7, 1≤odd7u2033 g+odd7u2033 ((finRotate 7).symm g) := by decide +kernel
private theorem odd7case2113 : ∀ g : Fin 7,
    let i := (thirdRotate102 7).symm g
    let U := odd7u2033 g
    let V := odd7u2033 ((finRotate 7).symm g)
    let D := (odd7d2033 i).val
    (U=0 ∧ V=1 ∧ D=1 ∧ odd7u2033 i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := by decide +kernel

private theorem odd7_signed_budget2113 (m U V D u : ℕ)
    (hs : (U=0 ∧ V=1 ∧ D=1 ∧ u=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1)) :
    ((m:ℤ)+1-U)*(7-(U:ℤ)-V) - (5*(m:ℤ)+6-U-V) ≤ (D:ℤ)*((m:ℤ)+u) := by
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

theorem grid_7_odd_short_shift2113 {m : ℕ} (hm : 5≤m) :
    GridSpan 7 (2*m+1) (2*m+7) (7*m+6) := by
  let u := odd7u2033
  let M (i : Fin 7) := m+u i
  let d := odd7d2033
  let w (j : Fin 2) := j.val
  have hu : ∀ i,u i≤1 := odd7u_bound2033
  have hur : (∑ i,u i)=6 := odd7u_sum2033
  have hR : (∑ i,M i)=7*m+6 := by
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
    have hh := odd7prev2113 g
    change 1≤u g+u ((finRotate 7).symm g) at hh
    dsimp [M]
    omega
  · intro i
    have h := odd7d_exact2033 i
    change (d i).val=(m+u i)+(m+u (finRotate 7 i))-(2*m+1)
    change (d i).val=u i+u (finRotate 7 i)-1 at h
    omega
  · intro g j
    have hg := hu g
    have hp := hu ((finRotate 7).symm g)
    have hj := j.isLt
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 7).symm g
    let t := 2*m+7-(M g+M ((finRotate 7).symm g))
    change ((d i).val+1)*((M i+t-1)/t)≤2*m+1-M g
    have ht : 4≤t := by
      have hg := hu g
      have hp := hu ((finRotate 7).symm g)
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<4) ht hMi
    have hmul := Nat.mul_le_mul (show (d i).val+1≤2 by have := (d i).isLt; omega) hc
    have hcap : m-1≤2*m+1-M g := by have hg:=hu g; dsimp [M]; omega
    refine hmul.trans ?_
    exact (show 2*((m+1+4-1)/4)≤m-1 by omega).trans hcap
  · intro g
    let i := (thirdRotate102 7).symm g
    let U := u g
    let V := u ((finRotate 7).symm g)
    let D := (d i).val
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate 7).symm g)
    have hs : (U=0 ∧ V=1 ∧ D=1 ∧ u i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := odd7case2113 g
    change (((2*m+1-(m+U))*(2*m+7-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+6)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m+1 by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+7 by omega),
      Nat.cast_sub (show m+V≤7*m+6-(m+U) by omega),
      Nat.cast_sub (show m+U≤7*m+6 by omega)]
    push_cast
    have H := odd7_signed_budget2113 m U V D (u i) hs
    linarith only [H]

#print axioms grid_7_odd_short_shift2113
end RectangularH3.EarlyTransport46
