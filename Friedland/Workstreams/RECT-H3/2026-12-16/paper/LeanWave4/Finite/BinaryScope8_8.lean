import FastBinaryTangent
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
import FastGF2Data8_8_20
import FastGF2Data8_8_21
import FastGF2Data8_8_23
import FastGF2Data8_8_24
import FastGF2Data8_8_26
import FastGF2Data8_8_28
import FastGF2Data8_8_30
import FastGF2Data8_8_33
import FastGF2Data8_8_35
import FastGF2Data8_8_38
import FastGF2Data8_8_42

namespace RectangularH3.Binary
theorem all_grid_8_8 {c : Nat} (h : Strict 8 8 c) :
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
  by_cases h20 : c = 20
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_20_verified
  by_cases h21 : c = 21
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_21_verified
  by_cases h22 : c = 22
  · subst c
    exact grid_on_smaller_critical_plateau (c := 23) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_23_verified)
  by_cases h23 : c = 23
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_23_verified
  by_cases h24 : c = 24
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_24_verified
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_26_verified)
  by_cases h26 : c = 26
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_26_verified
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_28_verified)
  by_cases h28 : c = 28
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_28_verified
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_30_verified)
  by_cases h30 : c = 30
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_30_verified
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 33) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_33_verified)
  by_cases h32 : c = 32
  · subst c
    exact grid_on_smaller_critical_plateau (c := 33) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_33_verified)
  by_cases h33 : c = 33
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_33_verified
  by_cases h34 : c = 34
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_35_verified)
  by_cases h35 : c = 35
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_35_verified
  by_cases h36 : c = 36
  · subst c
    exact grid_on_smaller_critical_plateau (c := 38) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_38_verified)
  by_cases h37 : c = 37
  · subst c
    exact grid_on_smaller_critical_plateau (c := 38) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_38_verified)
  by_cases h38 : c = 38
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_38_verified
  by_cases h39 : c = 39
  · subst c
    exact grid_on_smaller_critical_plateau (c := 42) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_42_verified)
  by_cases h40 : c = 40
  · subst c
    exact grid_on_smaller_critical_plateau (c := 42) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_42_verified)
  by_cases h41 : c = 41
  · subst c
    exact grid_on_smaller_critical_plateau (c := 42) (by decide) (by decide) (FastBinary.binary_span FastBinary.F8_8_42_verified)
  by_cases h42 : c = 42
  · subst c
    exact FastBinary.binary_grid (by decide) FastBinary.F8_8_42_verified
  by_cases h43 : c = 43
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h44 : c = 44
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h45 : c = 45
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h46 : c = 46
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h47 : c = 47
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h48 : c = 48
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_8_8
end RectangularH3.Binary
