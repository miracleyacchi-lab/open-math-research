import Plateau
import BinaryTangent
import GF2Data5_6_7
import GF2Data5_6_9
import GF2Data5_6_10
import GF2Data5_6_11
import GF2Data5_6_13
import GF2Data5_6_15
import GF2Data5_6_18
import GF2Data5_6_19

/-!
# Verified critical-rank plateau endpoints

Each endpoint supplies a literal tangent right inverse over F₂. Smaller
values of c within the same plateau are obtained by third-axis projection.
-/

namespace RectangularH3.Binary

theorem span_5_6_7 : SpanAt 5 6 7 :=
  binary_span F5_6_7_verified

theorem grid_5_6_7 : GridSpan 5 6 7 (expected 5 6 7) :=
  binary_grid (by decide) F5_6_7_verified

theorem span_5_6_9 : SpanAt 5 6 9 :=
  binary_span F5_6_9_verified

theorem grid_5_6_9 : GridSpan 5 6 9 (expected 5 6 9) :=
  binary_grid (by decide) F5_6_9_verified

theorem span_5_6_10 : SpanAt 5 6 10 :=
  binary_span F5_6_10_verified

theorem grid_5_6_10 : GridSpan 5 6 10 (expected 5 6 10) :=
  binary_grid (by decide) F5_6_10_verified

theorem span_5_6_11 : SpanAt 5 6 11 :=
  binary_span F5_6_11_verified

theorem grid_5_6_11 : GridSpan 5 6 11 (expected 5 6 11) :=
  binary_grid (by decide) F5_6_11_verified

theorem span_5_6_13 : SpanAt 5 6 13 :=
  binary_span F5_6_13_verified

theorem grid_5_6_13 : GridSpan 5 6 13 (expected 5 6 13) :=
  binary_grid (by decide) F5_6_13_verified

theorem span_5_6_15 : SpanAt 5 6 15 :=
  binary_span F5_6_15_verified

theorem grid_5_6_15 : GridSpan 5 6 15 (expected 5 6 15) :=
  binary_grid (by decide) F5_6_15_verified

theorem span_5_6_18 : SpanAt 5 6 18 :=
  binary_span F5_6_18_verified

theorem grid_5_6_18 : GridSpan 5 6 18 (expected 5 6 18) :=
  binary_grid (by decide) F5_6_18_verified

theorem span_5_6_19 : SpanAt 5 6 19 :=
  binary_span F5_6_19_verified

theorem grid_5_6_19 : GridSpan 5 6 19 (expected 5 6 19) :=
  binary_grid (by decide) F5_6_19_verified

theorem all_grid_5_6 {c : Nat} (h : Strict 5 6 c) :
    GridSpan 5 6 c (expected 5 6 c) := by
  have hl := h.ordered₂
  have hu : c < 20 := h.upper
  by_cases h7 : c = 7
  · subst c
    exact grid_5_6_7
  by_cases h8 : c = 8
  · subst c
    exact grid_on_smaller_critical_plateau (c := 9) (by decide) (by decide) span_5_6_9
  by_cases h9 : c = 9
  · subst c
    exact grid_5_6_9
  by_cases h10 : c = 10
  · subst c
    exact grid_5_6_10
  by_cases h11 : c = 11
  · subst c
    exact grid_5_6_11
  by_cases h12 : c = 12
  · subst c
    exact grid_on_smaller_critical_plateau (c := 13) (by decide) (by decide) span_5_6_13
  by_cases h13 : c = 13
  · subst c
    exact grid_5_6_13
  by_cases h14 : c = 14
  · subst c
    exact grid_on_smaller_critical_plateau (c := 15) (by decide) (by decide) span_5_6_15
  by_cases h15 : c = 15
  · subst c
    exact grid_5_6_15
  by_cases h16 : c = 16
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) span_5_6_18
  by_cases h17 : c = 17
  · subst c
    exact grid_on_smaller_critical_plateau (c := 18) (by decide) (by decide) span_5_6_18
  by_cases h18 : c = 18
  · subst c
    exact grid_5_6_18
  by_cases h19 : c = 19
  · subst c
    exact grid_5_6_19
  omega

#print axioms all_grid_5_6

end RectangularH3.Binary
