import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import GF2Data5_9_10
import GF2Data5_9_11
import GF2Data5_9_12
import GF2Data5_9_13
import GF2Data5_9_15
import GF2Data5_9_16
import GF2Data5_9_18
import GF2Data5_9_19
import GF2Data5_9_21
import GF2Data5_9_24
import GF2Data5_9_26

namespace RectangularH3.Binary
theorem all_grid_5_9 {c : Nat} (h : Strict 5 9 c) :
    GridSpan 5 9 c (expected 5 9 c) := by
  have hl := h.ordered₂
  have hu : c < 32 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact binary_grid (by decide) F5_9_10_verified
  by_cases h11 : c = 11
  · subst c
    exact binary_grid (by decide) F5_9_11_verified
  by_cases h12 : c = 12
  · subst c
    exact binary_grid (by decide) F5_9_12_verified
  by_cases h13 : c = 13
  · subst c
    exact binary_grid (by decide) F5_9_13_verified
  by_cases h14 : c = 14
  · subst c
    exact grid_on_smaller_critical_plateau (c := 15) (by decide) (by decide) (binary_span F5_9_15_verified)
  by_cases h15 : c = 15
  · subst c
    exact binary_grid (by decide) F5_9_15_verified
  by_cases h16 : c = 16
  · subst c
    exact binary_grid (by decide) F5_9_16_verified
  by_cases h17 : c = 17
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) (binary_span F5_9_18_verified)
  by_cases h18 : c = 18
  · subst c
    exact binary_grid (by decide) F5_9_18_verified
  by_cases h19 : c = 19
  · subst c
    exact binary_grid (by decide) F5_9_19_verified
  by_cases h20 : c = 20
  · subst c
    exact grid_on_smaller_critical_plateau (c := 21) (by decide) (by decide) (binary_span F5_9_21_verified)
  by_cases h21 : c = 21
  · subst c
    exact binary_grid (by decide) F5_9_21_verified
  by_cases h22 : c = 22
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F5_9_24_verified)
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) (binary_span F5_9_24_verified)
  by_cases h24 : c = 24
  · subst c
    exact binary_grid (by decide) F5_9_24_verified
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (binary_span F5_9_26_verified)
  by_cases h26 : c = 26
  · subst c
    exact binary_grid (by decide) F5_9_26_verified
  by_cases h27 : c = 27
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h28 : c = 28
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h29 : c = 29
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h30 : c = 30
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h31 : c = 31
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_5_9
end RectangularH3.Binary
