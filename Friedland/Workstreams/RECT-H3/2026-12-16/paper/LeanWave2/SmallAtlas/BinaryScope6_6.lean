import Plateau
import BinaryTangent
import GF2Data6_6_7
import GF2Data6_6_8
import GF2Data6_6_10
import GF2Data6_6_11
import GF2Data6_6_12
import GF2Data6_6_14
import GF2Data6_6_15
import GF2Data6_6_17
import GF2Data6_6_20
import GF2Data6_6_22
import GF2Data6_6_24

/-!
# Verified critical-rank plateau endpoints

Each endpoint supplies a literal tangent right inverse over F₂. Smaller
values of c within the same plateau are obtained by third-axis projection.
-/

namespace RectangularH3.Binary

theorem span_6_6_7 : SpanAt 6 6 7 :=
  binary_span F6_6_7_verified

theorem grid_6_6_7 : GridSpan 6 6 7 (expected 6 6 7) :=
  binary_grid (by decide) F6_6_7_verified

theorem span_6_6_8 : SpanAt 6 6 8 :=
  binary_span F6_6_8_verified

theorem grid_6_6_8 : GridSpan 6 6 8 (expected 6 6 8) :=
  binary_grid (by decide) F6_6_8_verified

theorem span_6_6_10 : SpanAt 6 6 10 :=
  binary_span F6_6_10_verified

theorem grid_6_6_10 : GridSpan 6 6 10 (expected 6 6 10) :=
  binary_grid (by decide) F6_6_10_verified

theorem span_6_6_11 : SpanAt 6 6 11 :=
  binary_span F6_6_11_verified

theorem grid_6_6_11 : GridSpan 6 6 11 (expected 6 6 11) :=
  binary_grid (by decide) F6_6_11_verified

theorem span_6_6_12 : SpanAt 6 6 12 :=
  binary_span F6_6_12_verified

theorem grid_6_6_12 : GridSpan 6 6 12 (expected 6 6 12) :=
  binary_grid (by decide) F6_6_12_verified

theorem span_6_6_14 : SpanAt 6 6 14 :=
  binary_span F6_6_14_verified

theorem grid_6_6_14 : GridSpan 6 6 14 (expected 6 6 14) :=
  binary_grid (by decide) F6_6_14_verified

theorem span_6_6_15 : SpanAt 6 6 15 :=
  binary_span F6_6_15_verified

theorem grid_6_6_15 : GridSpan 6 6 15 (expected 6 6 15) :=
  binary_grid (by decide) F6_6_15_verified

theorem span_6_6_17 : SpanAt 6 6 17 :=
  binary_span F6_6_17_verified

theorem grid_6_6_17 : GridSpan 6 6 17 (expected 6 6 17) :=
  binary_grid (by decide) F6_6_17_verified

theorem span_6_6_20 : SpanAt 6 6 20 :=
  binary_span F6_6_20_verified

theorem grid_6_6_20 : GridSpan 6 6 20 (expected 6 6 20) :=
  binary_grid (by decide) F6_6_20_verified

theorem span_6_6_22 : SpanAt 6 6 22 :=
  binary_span F6_6_22_verified

theorem grid_6_6_22 : GridSpan 6 6 22 (expected 6 6 22) :=
  binary_grid (by decide) F6_6_22_verified

theorem span_6_6_24 : SpanAt 6 6 24 :=
  binary_span F6_6_24_verified

theorem grid_6_6_24 : GridSpan 6 6 24 (expected 6 6 24) :=
  binary_grid (by decide) F6_6_24_verified

theorem all_grid_6_6 {c : Nat} (h : Strict 6 6 c) :
    GridSpan 6 6 c (expected 6 6 c) := by
  have hl := h.ordered₂
  have hu : c < 25 := h.upper
  by_cases h7 : c = 7
  · subst c
    exact grid_6_6_7
  by_cases h8 : c = 8
  · subst c
    exact grid_6_6_8
  by_cases h9 : c = 9
  · subst c
    exact grid_on_smaller_critical_plateau (c := 10) (by decide) (by decide) span_6_6_10
  by_cases h10 : c = 10
  · subst c
    exact grid_6_6_10
  by_cases h11 : c = 11
  · subst c
    exact grid_6_6_11
  by_cases h12 : c = 12
  · subst c
    exact grid_6_6_12
  by_cases h13 : c = 13
  · subst c
    exact grid_on_smaller_critical_plateau (c := 14) (by decide) (by decide) span_6_6_14
  by_cases h14 : c = 14
  · subst c
    exact grid_6_6_14
  by_cases h15 : c = 15
  · subst c
    exact grid_6_6_15
  by_cases h16 : c = 16
  · subst c
    exact grid_on_smaller_critical_plateau (c := 17) (by decide) (by decide) span_6_6_17
  by_cases h17 : c = 17
  · subst c
    exact grid_6_6_17
  by_cases h18 : c = 18
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) span_6_6_20
  by_cases h19 : c = 19
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) span_6_6_20
  by_cases h20 : c = 20
  · subst c
    exact grid_6_6_20
  by_cases h21 : c = 21
  · subst c
    exact grid_on_smaller_critical_plateau (c := 22) (by decide) (by decide) span_6_6_22
  by_cases h22 : c = 22
  · subst c
    exact grid_6_6_22
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) span_6_6_24
  by_cases h24 : c = 24
  · subst c
    exact grid_6_6_24
  omega

#print axioms all_grid_6_6

end RectangularH3.Binary
