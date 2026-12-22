import Plateau
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3
open scoped Nat

theorem outer_short_exact_rank2333 {a b t : Nat} (ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (ht:1≤t)(ht':t≤4) : expected a b (a+b-2+t)=(a*(2*b+t)+3)/4 := by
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
  have hT:a*t*(2*a-4+t)≤a*376 := (Nat.mul_le_mul (Nat.mul_le_mul_left a ht') (show 2*a-4+t≤94 by omega)).trans_eq (by ring)
  have hLt:a*376<D := by dsimp only[D,c]; omega
  have hUD := Nat.mul_le_mul_right D hu
  have hStep : D*(r-1)+D=D*r := by rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  change a*b*c ⌈/⌉ D=r
  exact (ceil_eq_iff hD hr).mpr ⟨by omega,by omega⟩
#print axioms outer_short_exact_rank2333
end RectangularH3
