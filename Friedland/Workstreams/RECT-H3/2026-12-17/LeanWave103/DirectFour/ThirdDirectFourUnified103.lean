import ThirdFourGrid103
import ThirdFiveDirectGrid103

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- All first axes ≥5 on the literal direct-four rank-equality branch. -/
theorem third_gap_direct_four_unified103 {a b : Nat} (ha : 5≤a) (hb : 17≤b)
    (hfour : expected a b (a+b+1)=(a*(2*b+3)) ⌈/⌉ 4) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases h : 6≤a
  · exact third_gap_direct_four_grid103 h hb hfour
  · have he : a=5 := by omega
    subst a
    exact third_gap_five_direct_grid103 hfour

#print axioms third_gap_direct_four_unified103
end RectangularH3.EarlyTransport46
