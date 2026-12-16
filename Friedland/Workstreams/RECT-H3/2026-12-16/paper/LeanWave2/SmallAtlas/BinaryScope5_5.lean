import Plateau
import BinaryTangent
import GF2Data5_5_6
import GF2Data5_5_7
import GF2Data5_5_8
import GF2Data5_5_10
import GF2Data5_5_12
import GF2Data5_5_14
import GF2Data5_5_15

/-!
# Verified critical-rank plateau endpoints

Each endpoint supplies a literal tangent right inverse over F₂. Smaller
values of c within the same plateau are obtained by third-axis projection.
-/

namespace RectangularH3.Binary

theorem span_5_5_6 : SpanAt 5 5 6 :=
  binary_span F5_5_6_verified

theorem grid_5_5_6 : GridSpan 5 5 6 (expected 5 5 6) :=
  binary_grid (by decide) F5_5_6_verified

theorem span_5_5_7 : SpanAt 5 5 7 :=
  binary_span F5_5_7_verified

theorem grid_5_5_7 : GridSpan 5 5 7 (expected 5 5 7) :=
  binary_grid (by decide) F5_5_7_verified

theorem span_5_5_8 : SpanAt 5 5 8 :=
  binary_span F5_5_8_verified

theorem grid_5_5_8 : GridSpan 5 5 8 (expected 5 5 8) :=
  binary_grid (by decide) F5_5_8_verified

theorem span_5_5_10 : SpanAt 5 5 10 :=
  binary_span F5_5_10_verified

theorem grid_5_5_10 : GridSpan 5 5 10 (expected 5 5 10) :=
  binary_grid (by decide) F5_5_10_verified

theorem span_5_5_12 : SpanAt 5 5 12 :=
  binary_span F5_5_12_verified

theorem grid_5_5_12 : GridSpan 5 5 12 (expected 5 5 12) :=
  binary_grid (by decide) F5_5_12_verified

theorem span_5_5_14 : SpanAt 5 5 14 :=
  binary_span F5_5_14_verified

theorem grid_5_5_14 : GridSpan 5 5 14 (expected 5 5 14) :=
  binary_grid (by decide) F5_5_14_verified

theorem span_5_5_15 : SpanAt 5 5 15 :=
  binary_span F5_5_15_verified

theorem grid_5_5_15 : GridSpan 5 5 15 (expected 5 5 15) :=
  binary_grid (by decide) F5_5_15_verified

theorem all_grid_5_5 {c : Nat} (h : Strict 5 5 c) :
    GridSpan 5 5 c (expected 5 5 c) := by
  have hl := h.ordered₂
  have hu : c < 16 := h.upper
  by_cases h6 : c = 6
  · subst c
    exact grid_5_5_6
  by_cases h7 : c = 7
  · subst c
    exact grid_5_5_7
  by_cases h8 : c = 8
  · subst c
    exact grid_5_5_8
  by_cases h9 : c = 9
  · subst c
    exact grid_on_smaller_critical_plateau (c := 10) (by decide) (by decide) span_5_5_10
  by_cases h10 : c = 10
  · subst c
    exact grid_5_5_10
  by_cases h11 : c = 11
  · subst c
    exact grid_on_smaller_critical_plateau (c := 12) (by decide) (by decide) span_5_5_12
  by_cases h12 : c = 12
  · subst c
    exact grid_5_5_12
  by_cases h13 : c = 13
  · subst c
    exact grid_on_smaller_critical_plateau (c := 14) (by decide) (by decide) span_5_5_14
  by_cases h14 : c = 14
  · subst c
    exact grid_5_5_14
  by_cases h15 : c = 15
  · subst c
    exact grid_5_5_15
  omega

#print axioms all_grid_5_5

end RectangularH3.Binary
