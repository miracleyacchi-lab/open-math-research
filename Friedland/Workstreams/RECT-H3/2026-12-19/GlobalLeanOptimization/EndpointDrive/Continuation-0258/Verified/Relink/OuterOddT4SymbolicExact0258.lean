import OuterOddT4SymbolicRoster0258
import T4EvenArithmetic0143

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat

/-- Actual raw roster on every odd maximum-rank fourth diagonal, with no
upper bound on the first axis and no fixed OUTER width bound. -/
theorem odd_t4_max_symbolic_roster0258 {a b c : ℕ}
    (ha:17≤a)(hab:a≤b)(hb:2*(a*a)-a<b)
    (hc:c=L a b+4)(hoa:a%2=1)(hob:b%2=1) :
    Nonempty (PureNumericRoster1858 a b c (expected a b c)) := by
  let h:=a/2
  let m:=b/2
  have haEq : a=OuterOddT4.A h := by dsimp [h,OuterOddT4.A];omega
  have hbEq : b=2*m+1 := by dsimp [m];omega
  have hcEq : c=2*m+OuterOddT4.A h+3 := by unfold L at hc;omega
  have hh : 8≤h := by dsimp [h];omega
  have hs : 2*(a*a)=8*(h*h)+6*h+1+a := by rw [haEq];unfold OuterOddT4.A;ring
  have hh2 : 8*h≤h*h := Nat.mul_le_mul_right h hh
  have hm : 10*h+12≤m := by omega
  have hc0 : c=a+b+2 := by unfold L at hc;omega
  have hr := (early_four_exact0143 (by omega : 4≤a) hab).mpr (by rw [if_neg (by omega)];exact hb)
  rw [←hc0] at hr
  have hr' : expected a b c=OuterOddT4.A h*m+3*h+2 := by
    rw [hr]
    rw [show a*(2*b+4)+3=1+(OuterOddT4.A h*m+3*h+2)*4 by
      rw [haEq,hbEq]
      unfold OuterOddT4.A
      ring, Nat.add_mul_div_right _ _ (by decide:0<4)]
    omega
  rw [hr',haEq,hbEq,hcEq]
  exact OuterOddT4.outer_odd_t4_symbolic_roster0258 hh hm

theorem grid_odd_t4_max_symbolic0258 {a b c : ℕ}
    (ha:17≤a)(hab:a≤b)(hb:2*(a*a)-a<b)
    (hc:c=L a b+4)(hoa:a%2=1)(hob:b%2=1) :
    GridSpan a b c (expected a b c) :=
  grid_of_pure_numeric_roster1858 (odd_t4_max_symbolic_roster0258 ha hab hb hc hoa hob).some

#print axioms odd_t4_max_symbolic_roster0258
#print axioms grid_odd_t4_max_symbolic0258
end RectangularH3.Backwards107
