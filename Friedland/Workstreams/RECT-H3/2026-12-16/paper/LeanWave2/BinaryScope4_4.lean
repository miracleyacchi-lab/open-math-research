import Plateau
import BinaryTangent
import GF2Data4_4_6
import GF2Data4_4_7
import GF2Data4_4_8

/-!
# Verified critical-rank plateau endpoints

Each endpoint supplies a literal tangent right inverse over F₂. Smaller
values of c within the same plateau are obtained by third-axis projection.
-/

namespace RectangularH3.Binary

theorem span_4_4_6 : SpanAt 4 4 6 :=
  binary_span F4_4_6_verified

theorem grid_4_4_6 : GridSpan 4 4 6 (expected 4 4 6) :=
  binary_grid (by decide) F4_4_6_verified

theorem span_4_4_7 : SpanAt 4 4 7 :=
  binary_span F4_4_7_verified

theorem grid_4_4_7 : GridSpan 4 4 7 (expected 4 4 7) :=
  binary_grid (by decide) F4_4_7_verified

theorem span_4_4_8 : SpanAt 4 4 8 :=
  binary_span F4_4_8_verified

theorem grid_4_4_8 : GridSpan 4 4 8 (expected 4 4 8) :=
  binary_grid (by decide) F4_4_8_verified

theorem all_grid_4_4 {c : Nat} (h : Strict 4 4 c) :
    GridSpan 4 4 c (expected 4 4 c) := by
  have hl := h.ordered₂
  have hu : c < 9 := h.upper
  by_cases h5 : c = 5
  · subst c
    exact grid_on_smaller_critical_plateau (c := 6) (by decide) (by decide) span_4_4_6
  by_cases h6 : c = 6
  · subst c
    exact grid_4_4_6
  by_cases h7 : c = 7
  · subst c
    exact grid_4_4_7
  by_cases h8 : c = 8
  · subst c
    exact grid_4_4_8
  omega

#print axioms all_grid_4_4

end RectangularH3.Binary
