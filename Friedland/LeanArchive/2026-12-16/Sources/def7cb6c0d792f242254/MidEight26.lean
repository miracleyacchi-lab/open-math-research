import Plateau
import FastBinaryTangent
import FastGF2Data8_8_20
import FastGF2Data8_8_21
import FastGF2Data8_8_23
import FastGF2Data8_8_24
import FastGF2Data8_8_26
namespace RectangularH3.Binary
theorem mid_eight_grid26 {c : Nat} (hl : 20 ≤ c) (hu : c ≤ 26) :
    GridSpan 8 8 c (expected 8 8 c) := by
  rcases (show c = 20 ∨ c = 21 ∨ c = 22 ∨ c = 23 ∨ c = 24 ∨ c = 25 ∨ c = 26 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_20_verified
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_21_verified
  · exact grid_on_smaller_critical_plateau (c := 23) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_23_verified)
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_23_verified
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_24_verified
  · exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_26_verified)
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_26_verified
#print axioms mid_eight_grid26
end RectangularH3.Binary
