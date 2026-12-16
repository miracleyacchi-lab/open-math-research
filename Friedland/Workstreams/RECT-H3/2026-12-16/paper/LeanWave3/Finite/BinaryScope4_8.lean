import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data4_8_11
import GF2Data4_8_12
import GF2Data4_8_14
import TernaryTangent
import GF3Data4_8_16

namespace RectangularH3.Binary
theorem all_grid_4_8 {c : Nat} (h : Strict 4 8 c) :
    GridSpan 4 8 c (expected 4 8 c) := by
  have hl := h.ordered₂
  have hu : c < 21 := h.upper
  by_cases h9 : c = 9
  · subst c
    exact ShortPlanes.four_short_grid _ _ (by decide) (by decide) (by decide)
  by_cases h10 : c = 10
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F4_8_11_verified
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F4_8_12_verified
  by_cases h13 : c = 13
  · subst c
    exact grid_on_smaller_critical_plateau (c := 14) (by decide) (by decide) (binary_span F4_8_14_verified)
  by_cases h14 : c = 14
  · subst c
    exact binary_grid (by decide) F4_8_14_verified
  by_cases h15 : c = 15
  · subst c
    exact grid_on_smaller_critical_plateau (c := 16) (by decide) (by decide) (Ternary.ternary_span Ternary.T4_8_16_verified)
  by_cases h16 : c = 16
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_8_16_verified
  by_cases h17 : c = 17
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h18 : c = 18
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h19 : c = 19
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h20 : c = 20
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_4_8
end RectangularH3.Binary
