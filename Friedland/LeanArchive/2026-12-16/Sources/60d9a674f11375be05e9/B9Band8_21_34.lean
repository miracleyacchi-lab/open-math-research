import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotGF2Data8_9_21
import QuotGF2Data8_9_22
import QuotGF2Data8_9_23
import QuotGF2Data8_9_25
import QuotGF2Data8_9_26
import QuotGF2Data8_9_28
import QuotGF2Data8_9_30
import QuotGF2Data8_9_31
import QuotGF2Data8_9_34

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_8_9_21 : GridSpan 8 9 21 (expected 8 9 21) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_21) (a := 8) (b := 9) (c := 21) (e := 30) (r := 42) (by decide) QuotientBinary.Q8_9_21_old QuotientBinary.Q8_9_21_proj
private theorem grid_8_9_22 : GridSpan 8 9 22 (expected 8 9 22) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_22) (a := 8) (b := 9) (c := 22) (e := 29) (r := 43) (by decide) QuotientBinary.Q8_9_22_old QuotientBinary.Q8_9_22_proj
private theorem grid_8_9_23 : GridSpan 8 9 23 (expected 8 9 23) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_23) (a := 8) (b := 9) (c := 23) (e := 28) (r := 44) (by decide) QuotientBinary.Q8_9_23_old QuotientBinary.Q8_9_23_proj
private theorem grid_8_9_25 : GridSpan 8 9 25 (expected 8 9 25) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_25) (a := 8) (b := 9) (c := 25) (e := 27) (r := 45) (by decide) QuotientBinary.Q8_9_25_old QuotientBinary.Q8_9_25_proj
private theorem span_8_9_25 : SpanAt 8 9 25 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_25
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_26 : GridSpan 8 9 26 (expected 8 9 26) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_26) (a := 8) (b := 9) (c := 26) (e := 26) (r := 46) (by decide) QuotientBinary.Q8_9_26_old QuotientBinary.Q8_9_26_proj
private theorem grid_8_9_28 : GridSpan 8 9 28 (expected 8 9 28) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_28) (a := 8) (b := 9) (c := 28) (e := 25) (r := 47) (by decide) QuotientBinary.Q8_9_28_old QuotientBinary.Q8_9_28_proj
private theorem span_8_9_28 : SpanAt 8 9 28 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_28
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_30 : GridSpan 8 9 30 (expected 8 9 30) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_30) (a := 8) (b := 9) (c := 30) (e := 24) (r := 48) (by decide) QuotientBinary.Q8_9_30_old QuotientBinary.Q8_9_30_proj
private theorem span_8_9_30 : SpanAt 8 9 30 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_30
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_31 : GridSpan 8 9 31 (expected 8 9 31) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_31) (a := 8) (b := 9) (c := 31) (e := 23) (r := 49) (by decide) QuotientBinary.Q8_9_31_old QuotientBinary.Q8_9_31_proj
private theorem grid_8_9_34 : GridSpan 8 9 34 (expected 8 9 34) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_34) (a := 8) (b := 9) (c := 34) (e := 22) (r := 50) (by decide) QuotientBinary.Q8_9_34_old QuotientBinary.Q8_9_34_proj
private theorem span_8_9_34 : SpanAt 8 9 34 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_34
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_8_9_21_34 {c : Nat} (h : Strict 8 9 c) (hlo : 21 ≤ c) (hhi : c ≤ 34) : GridSpan 8 9 c (expected 8 9 c) := by
  have hl := h.ordered₂
  have hu : c < 56 := h.upper
  by_cases h21 : c = 21
  · subst c
    exact grid_8_9_21
  by_cases h22 : c = 22
  · subst c
    exact grid_8_9_22
  by_cases h23 : c = 23
  · subst c
    exact grid_8_9_23
  by_cases h24 : c = 24
  · subst c
    exact grid_on_smaller_critical_plateau (c := 25) (by decide) (by decide) span_8_9_25
  by_cases h25 : c = 25
  · subst c
    exact grid_8_9_25
  by_cases h26 : c = 26
  · subst c
    exact grid_8_9_26
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) span_8_9_28
  by_cases h28 : c = 28
  · subst c
    exact grid_8_9_28
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) span_8_9_30
  by_cases h30 : c = 30
  · subst c
    exact grid_8_9_30
  by_cases h31 : c = 31
  · subst c
    exact grid_8_9_31
  by_cases h32 : c = 32
  · subst c
    exact grid_on_smaller_critical_plateau (c := 34) (by decide) (by decide) span_8_9_34
  by_cases h33 : c = 33
  · subst c
    exact grid_on_smaller_critical_plateau (c := 34) (by decide) (by decide) span_8_9_34
  by_cases h34 : c = 34
  · subst c
    exact grid_8_9_34
  omega
#print axioms grid_band_8_9_21_34
end RectangularH3.Binary
