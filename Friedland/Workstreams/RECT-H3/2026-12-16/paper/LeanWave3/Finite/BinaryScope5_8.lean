import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data5_8_9
import GF2Data5_8_11
import GF2Data5_8_12
import GF2Data5_8_13
import GF2Data5_8_14
import GF2Data5_8_16
import GF2Data5_8_18
import GF2Data5_8_20
import GF2Data5_8_22

namespace RectangularH3.Binary
theorem all_grid_5_8 {c : Nat} (h : Strict 5 8 c) :
    GridSpan 5 8 c (expected 5 8 c) := by
  have hl := h.ordered₂
  have hu : c < 28 := h.upper
  by_cases h9 : c = 9
  · subst c
    exact binary_grid (by decide) F5_8_9_verified
  by_cases h10 : c = 10
  · subst c
    exact grid_on_smaller_critical_plateau (c := 11) (by decide) (by decide) (ShortJoint.diagonal_even (by decide) (by decide) (by decide) (by decide))
  by_cases h11 : c = 11
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F5_8_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F5_8_13_verified
  by_cases h14 : c = 14
  · subst c
    exact binary_grid (by decide) F5_8_14_verified
  by_cases h15 : c = 15
  · subst c
    exact grid_on_smaller_critical_plateau (c := 16) (by decide) (by decide) (binary_span F5_8_16_verified)
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F5_8_16_verified
  by_cases h17 : c = 17
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) (binary_span F5_8_18_verified)
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F5_8_18_verified
  by_cases h19 : c = 19
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) (binary_span F5_8_20_verified)
  by_cases h20 : c = 20
  · subst c
    exact binary_grid (by decide) F5_8_20_verified
  by_cases h21 : c = 21
  · subst c
    exact grid_on_smaller_critical_plateau (c := 22) (by decide) (by decide) (binary_span F5_8_22_verified)
  by_cases h22 : c = 22
  · subst c
    exact binary_grid (by decide) F5_8_22_verified
  by_cases h23 : c = 23
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h24 : c = 24
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h25 : c = 25
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h26 : c = 26
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h27 : c = 27
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_5_8
end RectangularH3.Binary
