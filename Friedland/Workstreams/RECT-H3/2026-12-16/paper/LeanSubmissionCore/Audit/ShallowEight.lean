import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data8_8_9
import GF2Data8_8_10
import GF2Data8_8_11
import GF2Data8_8_12
import GF2Data8_8_13
import GF2Data8_8_15
import GF2Data8_8_16
import GF2Data8_8_18
import GF2Data8_8_19

namespace RectangularH3.Binary
theorem shallow_eight_grid {c : Nat} (h : Strict 8 8 c) (hc : c ≤ 19) :
    GridSpan 8 8 c (expected 8 8 c) := by
  have hl := h.ordered₂
  have hu : c < 49 := h.upper
  by_cases h9 : c = 9
  · subst c
    exact binary_grid (by decide) F8_8_9_verified
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F8_8_10_verified
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F8_8_11_verified
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F8_8_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F8_8_13_verified
  by_cases h14 : c = 14
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h15 : c = 15
  · subst c
    exact binary_grid (by decide) F8_8_15_verified
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F8_8_16_verified
  by_cases h17 : c = 17
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) (binary_span F8_8_18_verified)
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F8_8_18_verified
  by_cases h19 : c = 19
  · subst c
    exact binary_grid (by decide) F8_8_19_verified
  omega
#print axioms shallow_eight_grid
end RectangularH3.Binary
