import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data7_9_10
import GF2Data7_9_11
import GF2Data7_9_12
import GF2Data7_9_13
import GF2Data7_9_14
import GF2Data7_9_15
import GF2Data7_9_16
import GF2Data7_9_17
import GF2Data7_9_18
import GF2Data7_9_19
import GF2Data7_9_21
import GF2Data7_9_22
import GF2Data7_9_24
import GF2Data7_9_26
import GF2Data7_9_28
import GF2Data7_9_30
import GF2Data7_9_32
import GF2Data7_9_35
import GF2Data7_9_37
import GF2Data7_9_41

namespace RectangularH3.Binary
theorem all_grid_7_9 {c : Nat} (h : Strict 7 9 c) :
    GridSpan 7 9 c (expected 7 9 c) := by
  have hl := h.ordered₂
  have hu : c < 48 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F7_9_10_verified
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F7_9_11_verified
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F7_9_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F7_9_13_verified
  by_cases h14 : c = 14
  · subst c
    exact binary_grid (by decide) F7_9_14_verified
  by_cases h15 : c = 15
  · subst c
    exact binary_grid (by decide) F7_9_15_verified
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F7_9_16_verified
  by_cases h17 : c = 17
  · subst c
    exact binary_grid (by decide) F7_9_17_verified
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F7_9_18_verified
  by_cases h19 : c = 19
  · subst c
    exact binary_grid (by decide) F7_9_19_verified
  by_cases h20 : c = 20
  · subst c
    exact grid_on_smaller_critical_plateau (c := 21) (by decide) (by decide) (binary_span F7_9_21_verified)
  by_cases h21 : c = 21
  · subst c
    exact binary_grid (by decide) F7_9_21_verified
  by_cases h22 : c = 22
  · subst c
    exact binary_grid (by decide) F7_9_22_verified
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F7_9_24_verified)
  by_cases h24 : c = 24
  · subst c
    exact binary_grid (by decide) F7_9_24_verified
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (binary_span F7_9_26_verified)
  by_cases h26 : c = 26
  · subst c
    exact binary_grid (by decide) F7_9_26_verified
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) (binary_span F7_9_28_verified)
  by_cases h28 : c = 28
  · subst c
    exact binary_grid (by decide) F7_9_28_verified
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) (binary_span F7_9_30_verified)
  by_cases h30 : c = 30
  · subst c
    exact binary_grid (by decide) F7_9_30_verified
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 32) (by decide) (by decide) (binary_span F7_9_32_verified)
  by_cases h32 : c = 32
  · subst c
    exact binary_grid (by decide) F7_9_32_verified
  by_cases h33 : c = 33
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) (binary_span F7_9_35_verified)
  by_cases h34 : c = 34
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) (binary_span F7_9_35_verified)
  by_cases h35 : c = 35
  · subst c
    exact binary_grid (by decide) F7_9_35_verified
  by_cases h36 : c = 36
  · subst c
    exact grid_on_smaller_critical_plateau (c := 37) (by decide) (by decide) (binary_span F7_9_37_verified)
  by_cases h37 : c = 37
  · subst c
    exact binary_grid (by decide) F7_9_37_verified
  by_cases h38 : c = 38
  · subst c
    exact grid_on_smaller_critical_plateau (c := 41) (by decide) (by decide) (binary_span F7_9_41_verified)
  by_cases h39 : c = 39
  · subst c
    exact grid_on_smaller_critical_plateau (c := 41) (by decide) (by decide) (binary_span F7_9_41_verified)
  by_cases h40 : c = 40
  · subst c
    exact grid_on_smaller_critical_plateau (c := 41) (by decide) (by decide) (binary_span F7_9_41_verified)
  by_cases h41 : c = 41
  · subst c
    exact binary_grid (by decide) F7_9_41_verified
  by_cases h42 : c = 42
  · subst c
    exact Nodal.penultimate_grid h (by decide)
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
  omega
#print axioms all_grid_7_9
end RectangularH3.Binary
