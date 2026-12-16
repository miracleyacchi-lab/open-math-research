import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotientCase413
import TernaryTangent
import GF3Data4_9_19
import GF3Data4_9_17
import GF3Data4_9_15
import GF3Data4_9_12

namespace RectangularH3.Binary
theorem all_grid_4_9 {c : Nat} (h : Strict 4 9 c) :
    GridSpan 4 9 c (expected 4 9 c) := by
  have hl := h.ordered₂
  have hu : c < 24 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact ShortPlanes.four_short_grid _ _ (by decide) (by decide) (by decide)
  by_cases h11 : c = 11
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h12 : c = 12
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_9_12_verified
  by_cases h13 : c = 13
  · subst c
    exact QuotientBinary.grid_4_9_13
  by_cases h14 : c = 14
  · subst c
    exact grid_on_smaller_critical_plateau (c := 15) (by decide) (by decide) (Ternary.ternary_span Ternary.T4_9_15_verified)
  by_cases h15 : c = 15
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_9_15_verified
  by_cases h16 : c = 16
  · subst c
    exact grid_on_smaller_critical_plateau (c := 17) (by decide) (by decide) (Ternary.ternary_span Ternary.T4_9_17_verified)
  by_cases h17 : c = 17
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_9_17_verified
  by_cases h18 : c = 18
  · subst c
    exact grid_on_smaller_critical_plateau (c := 19) (by decide) (by decide) (Ternary.ternary_span Ternary.T4_9_19_verified)
  by_cases h19 : c = 19
  · subst c
    exact Ternary.ternary_grid (by decide) Ternary.T4_9_19_verified
  by_cases h20 : c = 20
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h21 : c = 21
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h22 : c = 22
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h23 : c = 23
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_4_9
end RectangularH3.Binary
