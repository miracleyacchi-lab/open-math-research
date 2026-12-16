import Lean.Elab.Tactic.Omega

/-! Exact disjointness of the paired positive remainder and the directed
long-side floor-cap criterion. Does not exclude the target GridSpan. -/
namespace RectangularH3.Four.PairedArithmetic
theorem disjoint {k l m D δ : Nat} (hk : D+3≤k) (hd : 0<δ)
    (hgap : k*l=m*(D+2)+δ)
    (q : Nat) (ha : q≤4) (hq : q*(m+1+l) ≤ 3*(2*m+1)) :
    q*(k+D+3)<3*(2*k+1) := by
  by_cases ht : q≤3
  · have hu := Nat.mul_le_mul_right (k+D+3) ht
    omega
  have h4 : q=4 := by omega
  subst q
  have hl : 2*l≤m := by omega
  apply Nat.lt_of_not_ge
  intro h
  have hb : k≤2*(D+2) := by omega
  have hx : k*l≤m*(D+2) := by
    calc
      k*l ≤ 2*(D+2)*l := Nat.mul_le_mul_right _ hb
      _ = 2*l*(D+2) := Nat.mul_right_comm _ _ _
      _ ≤ m*(D+2) := Nat.mul_le_mul_right _ hl
  omega

theorem floor_disjoint {b c k l m D δ : Nat}
    (hb : b=k+D+1) (hc : c=m+1+l)
    (hk : D+3≤k) (hd : 0<δ) (hgap : k*l=m*(D+2)+δ)
    (hm : m=b+D) :
    3*(2*m+1)+min 4 (3*(2*m+1)/c)*(b+2)<3*(4*b) := by
  let q := min 4 (3*(2*m+1)/c)
  have hq : q*c≤3*(2*m+1) := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)
  rw [hc] at hq
  have hr := disjoint hk hd hgap q (Nat.min_le_left ..) hq
  rw [show k+D+3=b+2 by omega] at hr
  change 3*(2*m+1)+q*(b+2)<3*(4*b)
  omega

#print axioms disjoint
#print axioms floor_disjoint
end RectangularH3.Four.PairedArithmetic
