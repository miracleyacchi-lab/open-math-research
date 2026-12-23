import EarlyRoundingExact0058

namespace RectangularH3.Backwards107
open scoped Nat

/-- Exact rather than asymptotic rounding in the arbitrary first-axis
even fifth diagonal. The uniform width is a sufficient integer budget. -/
theorem expected_even_t5_generic0933 {a m : ℕ} (ha : 7≤a) (hm : 3*(a*a)≤m) :
    expected a (2*m) (2*m+a+3)=a*m+a+(a+3)/4 := by
  have hAA : a≤a*a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤a by omega)
  have hab : a≤2*m := by omega
  let b:=2*m
  let D:=a+b+(a+b-2+5)-2
  let d:=4-(4*((a*(2*b+5)+3)/4)-a*(2*b+5))
  have hd : 1≤d := by dsimp only [d]; omega
  have hD : 4*m≤D := by dsimp [D,b]; omega
  have hmul : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have hpos : 0<a*a := Nat.mul_pos (by omega) (by omega)
  have h5 : 5*a≤a*a := by
    rw [Nat.mul_comm 5 a]
    exact Nat.mul_le_mul_left a (by omega)
  have hcost : a*5*(2*a-4+5)=10*(a*a)+5*a := by
    rw [show 2*a-4+5=2*a+1 by omega]
    ring
  have hineq : a*5*(2*a-4+5)<d*D := by omega
  have hr := (early_rounding_exact0058 (a:=a) (b:=b) (t:=5)
      (by omega) hab (by decide)).mpr hineq
  change expected a (2*m) (a+2*m-2+5)=(a*(2*(2*m)+5)+3)/4 at hr
  rw [show a+2*m-2+5=2*m+a+3 by omega] at hr
  rw [hr,show a*(2*(2*m)+5)+3=(5*a+3)+(a*m)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)]
  rw [show 5*a+3=(a+3)+a*4 by omega,Nat.add_mul_div_right _ _ (by decide : 0<4)]
  omega

theorem expected_odd_t5_generic0933 {a m : ℕ} (ha : 7≤a) (hm : 3*(a*a)≤m) :
    expected a (2*m+1) (2*m+a+4)=a*m+2*a-a/4 := by
  have hAA : a≤a*a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤a by omega)
  have hab : a≤2*m := by omega
  let b:=2*m+1
  let D:=a+b+(a+b-2+5)-2
  let d:=4-(4*((a*(2*b+5)+3)/4)-a*(2*b+5))
  have hd : 1≤d := by dsimp only [d]; omega
  have hD : 4*m≤D := by dsimp [D,b]; omega
  have hmul : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have hpos : 0<a*a := Nat.mul_pos (by omega) (by omega)
  have h5 : 5*a≤a*a := by
    rw [Nat.mul_comm 5 a]
    exact Nat.mul_le_mul_left a (by omega)
  have hcost : a*5*(2*a-4+5)=10*(a*a)+5*a := by
    rw [show 2*a-4+5=2*a+1 by omega]
    ring
  have hineq : a*5*(2*a-4+5)<d*D := by omega
  have hr := (early_rounding_exact0058 (a:=a) (b:=b) (t:=5)
      (by omega) (by dsimp[b];omega) (by decide)).mpr hineq
  change expected a (2*m+1) (a+(2*m+1)-2+5)=(a*(2*(2*m+1)+5)+3)/4 at hr
  rw [show a+(2*m+1)-2+5=2*m+a+4 by omega] at hr
  rw [hr,show a*(2*(2*m+1)+5)+3=(7*a+3)+(a*m)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)]
  omega

#print axioms expected_even_t5_generic0933
#print axioms expected_odd_t5_generic0933
end RectangularH3.Backwards107
