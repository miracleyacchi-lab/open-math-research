import Plateau
import FastBinaryTangent
import FastGF2Data8_8_42
namespace RectangularH3.Binary
theorem large_eight_grid {c : Nat} (hl : 39 ≤ c) (hu : c ≤ 42) :
    GridSpan 8 8 c (expected 8 8 c) := by
  have hw : SpanAt 8 8 42 := FastBinary.binary_span FastBinary.F8_8_42_verified
  rcases (show c = 39 ∨ c = 40 ∨ c = 41 ∨ c = 42 by omega) with rfl|rfl|rfl|rfl
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hw
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hw
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hw
  · exact FastBinary.binary_grid (by decide) FastBinary.F8_8_42_verified
#print axioms large_eight_grid
end RectangularH3.Binary
