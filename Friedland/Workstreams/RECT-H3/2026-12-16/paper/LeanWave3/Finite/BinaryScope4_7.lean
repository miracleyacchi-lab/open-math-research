import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data4_7_9
import GF2Data4_7_10
import GF2Data4_7_13
import TernaryTangent
import GF3Data4_7_12

namespace RectangularH3.Binary
theorem all_grid_4_7 {c : Nat} (h : Strict 4 7 c) :
    GridSpan 4 7 c (expected 4 7 c) := by
  have hl := h.ordered₂
  have hu : c < 18 := h.upper
  by_cases h8 : c = 8
  · subst c
    exact ShortPlanes.four_short_grid _ _ (by decide) (by decide) (by decide)
  by_cases h9 : c = 9
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F4_7_10_verified
  by_cases h11 : c = 11
  · subst c
    exact grid_on_smaller_critical_plateau (c := 12) (by decide) (by decide) (Ternary.ternary_span Ternary.T4_7_12_verified)
  by_cases h12 : c = 12
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_7_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F4_7_13_verified
  by_cases h14 : c = 14
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h15 : c = 15
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h16 : c = 16
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h17 : c = 17
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_4_7
end RectangularH3.Binary
