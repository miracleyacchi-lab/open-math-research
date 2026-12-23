import EarlyRoundingExact0058
namespace RectangularH3.Backwards107
open scoped Nat

/-- The true OUTER width budget already supplies all near diagonals
6≤c-L≤8, without the wider cubic sufficient threshold. -/
theorem outer_variable_rank1015 {a m p t : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hp : p≤1)
    (hb : 400*a≤2*m+p) (ht : 6≤t) (ht' : t≤8) :
    4*(a*a)≤m ∧
    expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4 := by
  have hm : 200*a≤m := by omega
  have ham : 4*(a*a)≤200*a := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right a (show 4*a≤200 by omega)
  have hA : a≤2*m+p := by omega
  let b:=2*m+p
  let D:=a+b+(a+b-2+t)-2
  let d:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
  have hd : 1≤d := by dsimp only [d]; omega
  have hD : 800*a≤D := by dsimp [D,b]; omega
  have hmul : D≤d*D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D hd
  have hcost : a*t*(2*a-4+t)≤a*8*98 := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left a ht') (by omega)
  have hcost' : a*8*98=784*a := by ring
  have hineq : a*t*(2*a-4+t)<d*D := by omega
  have hr := (early_rounding_exact0058 (a:=a) (b:=b) (t:=t)
      (by omega) hA (by omega)).mpr hineq
  change expected a (2*m+p) (a+(2*m+p)-2+t) =
    (a*(2*(2*m+p)+t)+3)/4 at hr
  rw [show a+(2*m+p)-2+t=2*m+p+a-2+t by omega,
      show a*(2*(2*m+p)+t)+3=(a*(2*p+t)+3)+(a*m)*4 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0<4)] at hr
  exact ⟨ham.trans hm,by omega⟩
#print axioms outer_variable_rank1015
end RectangularH3.Backwards107
