import SixEightGapThree104
import EightMiddleGapThree104
import ThirdSmallExactGates104
import ThirdDirectFourUnified103

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- All widths at first axis eight, on the actual third-gap integer grid. -/
theorem third_gap_eight_all104 {b : Nat} (hb : 8≤b) :
    GridSpan 8 b (8+b+1) (expected 8 b (8+b+1)) := by
  by_cases hh : b≤20
  · exact third_gap_low_widths_8_104 b hb hh
  by_cases hh' : b≤37
  · exact third_gap_eight_middle104 b (by omega) hh'
  exact third_gap_direct_four_unified103 (by decide) (by omega)
    ((third_eight_direct_iff104 b).2 (by omega))

#print axioms third_gap_eight_all104
end RectangularH3.EarlyTransport46
