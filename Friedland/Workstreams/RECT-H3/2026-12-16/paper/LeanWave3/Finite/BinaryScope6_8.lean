import FastBinaryTangent
import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data6_8_9
import GF2Data6_8_10
import GF2Data6_8_11
import GF2Data6_8_12
import GF2Data6_8_13
import GF2Data6_8_14
import GF2Data6_8_15
import GF2Data6_8_16
import GF2Data6_8_18
import GF2Data6_8_20
import GF2Data6_8_21
import GF2Data6_8_24
import FastGF2Data6_8_26
import FastGF2Data6_8_29

namespace RectangularH3.Binary
theorem all_grid_6_8 {c : Nat} (h : Strict 6 8 c) :
    GridSpan 6 8 c (expected 6 8 c) := by
  have hl := h.ordered₂
  have hu : c < 35 := h.upper
  by_cases h9 : c = 9
  · subst c
    exact binary_grid (by decide) F6_8_9_verified
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F6_8_10_verified
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F6_8_11_verified
  by_cases h12 : c = 12
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F6_8_13_verified
  by_cases h14 : c = 14
  · subst c
    exact binary_grid (by decide) F6_8_14_verified
  by_cases h15 : c = 15
  · subst c
    exact binary_grid (by decide) F6_8_15_verified
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F6_8_16_verified
  by_cases h17 : c = 17
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) (binary_span F6_8_18_verified)
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F6_8_18_verified
  by_cases h19 : c = 19
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) (binary_span F6_8_20_verified)
  by_cases h20 : c = 20
  · subst c
    exact binary_grid (by decide) F6_8_20_verified
  by_cases h21 : c = 21
  · subst c
    exact binary_grid (by decide) F6_8_21_verified
  by_cases h22 : c = 22
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F6_8_24_verified)
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F6_8_24_verified)
  by_cases h24 : c = 24
  · subst c
    exact binary_grid (by decide) F6_8_24_verified
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (FastBinary.binary_span FastBinary.F6_8_26_verified)
  by_cases h26 : c = 26
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F6_8_26_verified
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 29) (by decide) (by decide) (FastBinary.binary_span FastBinary.F6_8_29_verified)
  by_cases h28 : c = 28
  · subst c
    exact grid_on_smaller_critical_plateau (c := 29) (by decide) (by decide) (FastBinary.binary_span FastBinary.F6_8_29_verified)
  by_cases h29 : c = 29
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F6_8_29_verified
  by_cases h30 : c = 30
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h31 : c = 31
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h32 : c = 32
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h33 : c = 33
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h34 : c = 34
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_6_8
end RectangularH3.Binary
