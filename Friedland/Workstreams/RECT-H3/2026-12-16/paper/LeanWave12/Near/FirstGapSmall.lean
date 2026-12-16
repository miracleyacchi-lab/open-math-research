import Gap4_10_13Grid
import Gap4_11_14Grid
import Gap4_12_15Grid
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.OneSided

theorem first_gap_four_10_12 {b c : ℕ} (hb : 10≤b) (hB : b≤12) (hc : c=L 4 b+1) :
    GridSpan 4 b c (expected 4 b c) := by
  subst c
  interval_cases b
  · exact Ternary.Gap4_10_13.exact_grid
  · exact Ternary.Gap4_11_14.exact_grid
  · exact Ternary.Gap4_12_15.exact_grid

#print axioms first_gap_four_10_12
end RectangularH3.OneSided
