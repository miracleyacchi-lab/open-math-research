import Plateau
import BinaryTangent
import GF2Data4_5_7
import GF2Data4_5_8
import GF2Data4_5_10
import GF2Data4_5_11

/-!
# Verified critical-rank plateau endpoints

Each endpoint supplies a literal tangent right inverse over F₂. Smaller
values of c within the same plateau are obtained by third-axis projection.
-/

namespace RectangularH3.Binary

theorem span_4_5_7 : SpanAt 4 5 7 :=
  binary_span F4_5_7_verified

theorem grid_4_5_7 : GridSpan 4 5 7 (expected 4 5 7) :=
  binary_grid (by decide) F4_5_7_verified

theorem span_4_5_8 : SpanAt 4 5 8 :=
  binary_span F4_5_8_verified

theorem grid_4_5_8 : GridSpan 4 5 8 (expected 4 5 8) :=
  binary_grid (by decide) F4_5_8_verified

theorem span_4_5_10 : SpanAt 4 5 10 :=
  binary_span F4_5_10_verified

theorem grid_4_5_10 : GridSpan 4 5 10 (expected 4 5 10) :=
  binary_grid (by decide) F4_5_10_verified

theorem span_4_5_11 : SpanAt 4 5 11 :=
  binary_span F4_5_11_verified

theorem grid_4_5_11 : GridSpan 4 5 11 (expected 4 5 11) :=
  binary_grid (by decide) F4_5_11_verified

theorem all_grid_4_5 {c : Nat} (h : Strict 4 5 c) :
    GridSpan 4 5 c (expected 4 5 c) := by
  have hl := h.ordered₂
  have hu : c < 12 := h.upper
  by_cases h6 : c = 6
  · subst c
    exact grid_on_smaller_critical_plateau (c := 7) (by decide) (by decide) span_4_5_7
  by_cases h7 : c = 7
  · subst c
    exact grid_4_5_7
  by_cases h8 : c = 8
  · subst c
    exact grid_4_5_8
  by_cases h9 : c = 9
  · subst c
    exact grid_on_smaller_critical_plateau (c := 10) (by decide) (by decide) span_4_5_10
  by_cases h10 : c = 10
  · subst c
    exact grid_4_5_10
  by_cases h11 : c = 11
  · subst c
    exact grid_4_5_11
  omega

#print axioms all_grid_4_5

end RectangularH3.Binary
