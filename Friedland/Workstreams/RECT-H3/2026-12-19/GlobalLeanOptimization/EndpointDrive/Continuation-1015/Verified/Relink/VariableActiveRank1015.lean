import EarlyRoundingExact0058
namespace RectangularH3.Backwards107
open scoped Nat

/-- Uniform sufficient width for the true near diagonal rounding. -/
theorem variable_active_rank1015 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 1≤t)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    expected a (2*m+p) (2*m+p+a-2+t) =
      a*m+(a*(2*p+t)+3)/4 := by
  let b:=2*m+p
  let D:=a+b+(a+b-2+t)-2
  let d:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
  have hAA : a≤a*a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤a by omega)
  have hd : 1≤d := by dsimp only [d]; omega
  have hD : m≤D := by dsimp [D,b]; omega
  have hmul : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have hpos : 0<a*a := Nat.mul_pos (by omega) (by omega)
  have hineq : a*t*(2*a-4+t)<d*D := by omega
  have hr := (early_rounding_exact0058 (a:=a) (b:=b) (t:=t)
      (by omega) (by dsimp[b];omega) ht).mpr hineq
  change expected a (2*m+p) (a+(2*m+p)-2+t) =
    (a*(2*(2*m+p)+t)+3)/4 at hr
  rw [show a+(2*m+p)-2+t=2*m+p+a-2+t by omega,
      show a*(2*(2*m+p)+t)+3=(a*(2*p+t)+3)+(a*m)*4 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0<4)] at hr
  omega
#print axioms variable_active_rank1015
end RectangularH3.Backwards107
