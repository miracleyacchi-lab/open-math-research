import FastBinaryTangent
import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data7_8_9
import GF2Data7_8_10
import GF2Data7_8_11
import GF2Data7_8_12
import GF2Data7_8_13
import GF2Data7_8_15
import GF2Data7_8_16
import GF2Data7_8_17
import GF2Data7_8_18
import GF2Data7_8_20
import GF2Data7_8_21
import GF2Data7_8_23
import GF2Data7_8_25
import FastGF2Data7_8_27
import FastGF2Data7_8_29
import FastGF2Data7_8_32
import FastGF2Data7_8_35

namespace RectangularH3.Binary
theorem all_grid_7_8 {c : Nat} (h : Strict 7 8 c) :
    GridSpan 7 8 c (expected 7 8 c) := by
  have hl := h.ordered₂
  have hu : c < 42 := h.upper
  by_cases h9 : c = 9
  · subst c
    exact binary_grid (by decide) F7_8_9_verified
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F7_8_10_verified
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F7_8_11_verified
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F7_8_12_verified
  by_cases h13 : c = 13
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h14 : c = 14
  · subst c
    exact grid_on_smaller_critical_plateau (c := 15) (by decide) (by decide) (binary_span F7_8_15_verified)
  by_cases h15 : c = 15
  · subst c
    exact binary_grid (by decide) F7_8_15_verified
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F7_8_16_verified
  by_cases h17 : c = 17
  · subst c
    exact binary_grid (by decide) F7_8_17_verified
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F7_8_18_verified
  by_cases h19 : c = 19
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) (binary_span F7_8_20_verified)
  by_cases h20 : c = 20
  · subst c
    exact binary_grid (by decide) F7_8_20_verified
  by_cases h21 : c = 21
  · subst c
    exact binary_grid (by decide) F7_8_21_verified
  by_cases h22 : c = 22
  · subst c
    exact grid_on_smaller_critical_plateau (c := 23) (by decide) (by decide) (binary_span F7_8_23_verified)
  by_cases h23 : c = 23
  · subst c
    exact binary_grid (by decide) F7_8_23_verified
  by_cases h24 : c = 24
  · subst c
    exact grid_on_smaller_critical_plateau (c := 25) (by decide) (by decide) (binary_span F7_8_25_verified)
  by_cases h25 : c = 25
  · subst c
    exact binary_grid (by decide) F7_8_25_verified
  by_cases h26 : c = 26
  · subst c
    exact grid_on_smaller_critical_plateau (c := 27) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_27_verified)
  by_cases h27 : c = 27
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F7_8_27_verified
  by_cases h28 : c = 28
  · subst c
    exact grid_on_smaller_critical_plateau (c := 29) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_29_verified)
  by_cases h29 : c = 29
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F7_8_29_verified
  by_cases h30 : c = 30
  · subst c
    exact grid_on_smaller_critical_plateau (c := 32) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_32_verified)
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 32) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_32_verified)
  by_cases h32 : c = 32
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F7_8_32_verified
  by_cases h33 : c = 33
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_35_verified)
  by_cases h34 : c = 34
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) (FastBinary.binary_span FastBinary.F7_8_35_verified)
  by_cases h35 : c = 35
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F7_8_35_verified
  by_cases h36 : c = 36
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h37 : c = 37
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h38 : c = 38
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h39 : c = 39
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h40 : c = 40
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h41 : c = 41
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_7_8
end RectangularH3.Binary
