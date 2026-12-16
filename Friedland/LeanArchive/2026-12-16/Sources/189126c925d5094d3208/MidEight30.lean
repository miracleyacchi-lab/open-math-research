import MidEight26
import FastGF2Data8_8_28
import FastGF2Data8_8_30
namespace RectangularH3.Binary
theorem mid_eight_grid30 {c : Nat} (hl : 20 ≤ c) (hu : c ≤ 30) :
    GridSpan 8 8 c (expected 8 8 c) := by
  by_cases h : c ≤ 26
  · exact mid_eight_grid26 hl h
  rcases (show c = 27 ∨ c = 28 ∨ c = 29 ∨ c = 30 by omega) with rfl|rfl|rfl|rfl
  · exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_28_verified)
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_28_verified
  · exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_30_verified)
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_30_verified
#print axioms mid_eight_grid30
end RectangularH3.Binary
