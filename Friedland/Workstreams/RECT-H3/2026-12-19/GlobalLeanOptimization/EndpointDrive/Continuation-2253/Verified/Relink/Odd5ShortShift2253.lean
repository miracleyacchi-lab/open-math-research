import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private def odd5u2253 (i : Fin 5) : ℕ :=
  if i.val=0 then 0 else 1
private def odd5d2253 (i : Fin 5) : Fin 2 :=
  (#[0,1,1,1,0] : Array (Fin 2))[i.val]!

private theorem odd5u_bound2253 : ∀ i,odd5u2253 i≤1 := by decide +kernel
private theorem odd5u_sum2253 : (∑ i,odd5u2253 i)=4 := by decide +kernel
private theorem odd5d_exact2253 : ∀ i,
    (odd5d2253 i).val=odd5u2253 i+odd5u2253 (finRotate 5 i)-1 := by decide +kernel
private theorem odd5prev2253 : ∀ g : Fin 5, 1≤odd5u2253 g+odd5u2253 ((finRotate 5).symm g) := by decide +kernel
private theorem odd5case2253 : ∀ g : Fin 5,
    let i := (thirdRotate102 5).symm g
    let U := odd5u2253 g
    let V := odd5u2253 ((finRotate 5).symm g)
    let D := (odd5d2253 i).val
    (U=0 ∧ V=1 ∧ D=1 ∧ odd5u2253 i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := by decide +kernel

private theorem odd5_signed_budget2253 (m U V D u : ℕ)
    (hs : (U=0 ∧ V=1 ∧ D=1 ∧ u=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1)) :
    ((m:ℤ)+1-U)*(5-(U:ℤ)-V) - (3*(m:ℤ)+4-U-V) ≤ (D:ℤ)*((m:ℤ)+u) := by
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

theorem grid_5_odd_short_shift2253 {m : ℕ} (hm : 4≤m) :
    GridSpan 5 (2*m+1) (2*m+5) (5*m+4) := by
  let u := odd5u2253
  let M (i : Fin 5) := m+u i
  let d := odd5d2253
  let w (j : Fin 2) := j.val
  have hu : ∀ i,u i≤1 := odd5u_bound2253
  have hur : (∑ i,u i)=4 := odd5u_sum2253
  have hR : (∑ i,M i)=5*m+4 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hur]
    rfl
  apply grid_of_outer_shift_budget2033 (by decide : 4≤5) M hR d w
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
    have hp := hu ((finRotate 5).symm g)
    dsimp [M]
    omega
  · intro g
    have hh := odd5prev2253 g
    change 1≤u g+u ((finRotate 5).symm g) at hh
    dsimp [M]
    omega
  · intro i
    have h := odd5d_exact2253 i
    change (d i).val=(m+u i)+(m+u (finRotate 5 i))-(2*m+1)
    change (d i).val=u i+u (finRotate 5 i)-1 at h
    omega
  · intro g j
    have hg := hu g
    have hp := hu ((finRotate 5).symm g)
    have hj := j.isLt
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 5).symm g
    let t := 2*m+5-(M g+M ((finRotate 5).symm g))
    change ((d i).val+1)*((M i+t-1)/t)≤2*m+1-M g
    have ht : 3≤t := by
      have hg := hu g
      have hp := hu ((finRotate 5).symm g)
      dsimp [t,M]
      omega
    have hMi : M i≤m+1 := by have hi:=hu i; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<3) ht hMi
    have hmul := Nat.mul_le_mul (show (d i).val+1≤2 by have := (d i).isLt; omega) hc
    have hcap : m≤2*m+1-M g := by have hg:=hu g; dsimp [M]; omega
    refine hmul.trans ?_
    exact (show 2*((m+1+3-1 )/3)≤m by omega).trans hcap
  · intro g
    let i := (thirdRotate102 5).symm g
    let U := u g
    let V := u ((finRotate 5).symm g)
    let D := (d i).val
    have hU : U≤1 := hu g
    have hV : V≤1 := hu ((finRotate 5).symm g)
    have hs : (U=0 ∧ V=1 ∧ D=1 ∧ u i=1) ∨ (U=1 ∧ V=0 ∧ D=1) ∨ (U=1 ∧ V=1) := odd5case2253 g
    change (((2*m+1-(m+U))*(2*m+5-((m+U)+(m+V))) : ℕ):ℤ) -
      (((5*m+4)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m+1 by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+5 by omega),
      Nat.cast_sub (show m+V≤5*m+4-(m+U) by omega),
      Nat.cast_sub (show m+U≤5*m+4 by omega)]
    push_cast
    have H := odd5_signed_budget2253 m U V D (u i) hs
    linarith only [H]

#print axioms grid_5_odd_short_shift2253
end RectangularH3.EarlyTransport46
