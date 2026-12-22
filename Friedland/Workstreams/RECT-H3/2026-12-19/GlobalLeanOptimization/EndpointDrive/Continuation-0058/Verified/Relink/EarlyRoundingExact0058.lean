import Plateau
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3
open scoped Nat

/-- Exact lower-tail condition, including every width where the old coarse
Outer threshold is unnecessary.  The correction is nonnegative on this range. -/
theorem early_rounding_exact0058 {a b t : Nat} (ha : 4≤a) (hab : a≤b) (ht : 1≤t) :
    expected a b (a+b-2+t) = (a*(2*b+t)+3)/4 ↔
    a*t*(2*a-4+t) < (4 - (4*((a*(2*b+t)+3)/4)-a*(2*b+t)))*(a+b+(a+b-2+t)-2) := by
  let c:=a+b-2+t
  let D:=a+b+c-2
  let S:=a*(2*b+t)
  let r:=(S+3)/4
  let u:=4*r-S
  have hLo: S≤4*r := by dsimp only[r]; omega
  have hHi: 4*r≤S+3 := by dsimp only[r]; omega
  have hu:u≤3 := by dsimp only[u]; omega
  have hNat:4*r=S+u := by dsimp only[u]; omega
  have hD:0<D := by dsimp only[D,c]; omega
  have hA:0<S := Nat.mul_pos (by omega) (by omega)
  have hr:0<r := by omega
  have hI : 4*(D*r)=4*(a*b*c)+a*t*(2*a-4+t)+u*D := by
    apply Int.ofNat_inj.mp
    have hNatZ : (4:ℤ)*r=(a:ℤ)*(2*(b:ℤ)+t)+u := by
      exact_mod_cast (show 4*r=a*(2*b+t)+u from hNat)
    have hcZ : (c:ℤ)=(a:ℤ)+b-2+t := by
      dsimp only[c]
      push_cast [Nat.cast_sub (show 2≤a+b by omega)]
      rfl
    have hDZ : (D:ℤ)=(a:ℤ)+b+c-2 := by
      dsimp only[D]
      push_cast [Nat.cast_sub (show 2≤a+b+c by omega)]
      rfl
    push_cast [Nat.cast_sub (show 4≤2*a by omega)]
    calc
      (4:ℤ)*((D:ℤ)*(r:ℤ))=(D:ℤ)*(4*(r:ℤ)) := by ring
      _ = _ := by rw [hNatZ,hDZ,hcZ]; ring
  have hStep : D*(r-1)+D=D*r := by rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  have hSplit : (4-u)*D+u*D=4*D := by
    rw [←Nat.add_mul,show 4-u+u=4 by omega]
  change a*b*c ⌈/⌉ D = r ↔ a*t*(2*a-4+t) < (4-u)*D
  rw [ceil_eq_iff hD hr]
  constructor
  · intro h
    omega
  · intro h
    constructor <;> omega
#print axioms early_rounding_exact0058
end RectangularH3
