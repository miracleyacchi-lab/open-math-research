import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import GF2Data6_7_8
import GF2Data6_7_9
import GF2Data6_7_10
import GF2Data6_7_11
import GF2Data6_7_12
import GF2Data6_7_13
import GF2Data6_7_14
import GF2Data6_7_16
import GF2Data6_7_17
import GF2Data6_7_19
import GF2Data6_7_22
import GF2Data6_7_24

namespace RectangularH3.Binary
theorem all_grid_6_7 {c : Nat} (h : Strict 6 7 c) :
    GridSpan 6 7 c (expected 6 7 c) := by
  have hl := h.ordered₂
  have hu : c < 30 := h.upper
  by_cases h8 : c = 8
  · subst c
    exact binary_grid (by decide) F6_7_8_verified
  by_cases h9 : c = 9
  · subst c
    exact binary_grid (by decide) F6_7_9_verified
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F6_7_10_verified
  by_cases h11 : c = 11
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F6_7_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F6_7_13_verified
  by_cases h14 : c = 14
  · subst c
    exact binary_grid (by decide) F6_7_14_verified
  by_cases h15 : c = 15
  · subst c
    exact grid_on_smaller_critical_plateau (c := 16) (by decide) (by decide) (binary_span F6_7_16_verified)
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F6_7_16_verified
  by_cases h17 : c = 17
  · subst c
    exact binary_grid (by decide) F6_7_17_verified
  by_cases h18 : c = 18
  · subst c
    exact grid_on_smaller_critical_plateau (c := 19) (by decide) (by decide) (binary_span F6_7_19_verified)
  by_cases h19 : c = 19
  · subst c
    exact binary_grid (by decide) F6_7_19_verified
  by_cases h20 : c = 20
  · subst c
    exact grid_on_smaller_critical_plateau (c := 22) (by decide) (by decide) (binary_span F6_7_22_verified)
  by_cases h21 : c = 21
  · subst c
    exact grid_on_smaller_critical_plateau (c := 22) (by decide) (by decide) (binary_span F6_7_22_verified)
  by_cases h22 : c = 22
  · subst c
    exact binary_grid (by decide) F6_7_22_verified
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F6_7_24_verified)
  by_cases h24 : c = 24
  · subst c
    exact binary_grid (by decide) F6_7_24_verified
  by_cases h25 : c = 25
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h26 : c = 26
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h27 : c = 27
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h28 : c = 28
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h29 : c = 29
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_6_7
end RectangularH3.Binary
