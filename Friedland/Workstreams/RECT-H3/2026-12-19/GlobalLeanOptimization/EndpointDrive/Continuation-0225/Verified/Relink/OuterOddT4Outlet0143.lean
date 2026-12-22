import OuterOddT4ActualRoster0143
import OuterShortExactRank2333
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat

theorem outer_odd_t4_grid0143 {a b c : Nat}
    (ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (hc:c=L a b+4)(hoa:a%2=1)(hob:b%2=1) :
    GridSpan a b c (expected a b c) := by
  let h:=a/2
  let m:=b/2
  have haEq : a=OuterOddT4.A h := by dsimp [h,OuterOddT4.A];omega
  have hbEq : b=2*m+1 := by dsimp [m];omega
  have hcEq : c=2*m+OuterOddT4.A h+3 := by unfold L at hc;omega
  have hm : 4999≤m := by dsimp [m];omega
  have hh : 12≤h := by dsimp [h];omega
  have hh' : h≤23 := by dsimp [h];omega
  have hr:=outer_short_exact_rank2333 ha ha' hb (by decide:1≤(4:ℕ)) (by decide:4≤(4:ℕ))
  have hL : L a b=a+b-2 := rfl
  rw [←hL,←hc] at hr
  have hr' : expected a b c=OuterOddT4.A h*m+3*h+2 := by
    rw [hr]
    rw [show a*(2*b+4)+3=1+(OuterOddT4.A h*m+3*h+2)*4 by
      rw [haEq,hbEq]
      unfold OuterOddT4.A
      ring, Nat.add_mul_div_right _ _ (by decide:0<4)]
    omega
  rw [hr',haEq,hbEq,hcEq]
  exact OuterOddT4.outer_odd_t4_actual_grid0143 hh hh' hm
#print axioms outer_odd_t4_grid0143
end RectangularH3.Backwards107
