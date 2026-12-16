import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotGF2Data7_9_21
import QuotGF2Data7_9_22
import QuotGF2Data7_9_24
import QuotGF2Data7_9_26

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_7_9_21 : GridSpan 7 9 21 (expected 7 9 21) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_21) (a := 7) (b := 9) (c := 21) (e := 25) (r := 38) (by decide) QuotientBinary.Q7_9_21_old QuotientBinary.Q7_9_21_proj
private theorem grid_7_9_22 : GridSpan 7 9 22 (expected 7 9 22) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_22) (a := 7) (b := 9) (c := 22) (e := 24) (r := 39) (by decide) QuotientBinary.Q7_9_22_old QuotientBinary.Q7_9_22_proj
private theorem grid_7_9_24 : GridSpan 7 9 24 (expected 7 9 24) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_24) (a := 7) (b := 9) (c := 24) (e := 23) (r := 40) (by decide) QuotientBinary.Q7_9_24_old QuotientBinary.Q7_9_24_proj
private theorem span_7_9_24 : SpanAt 7 9 24 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_24
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_7_9_26 : GridSpan 7 9 26 (expected 7 9 26) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_26) (a := 7) (b := 9) (c := 26) (e := 22) (r := 41) (by decide) QuotientBinary.Q7_9_26_old QuotientBinary.Q7_9_26_proj
private theorem span_7_9_26 : SpanAt 7 9 26 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_26
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_7_9_21_26 {c : Nat} (h : Strict 7 9 c) (hlo : 21 ≤ c) (hhi : c ≤ 26) : GridSpan 7 9 c (expected 7 9 c) := by
  have hl := h.ordered₂
  have hu : c < 48 := h.upper
  by_cases h21 : c = 21
  · subst c
    exact grid_7_9_21
  by_cases h22 : c = 22
  · subst c
    exact grid_7_9_22
  by_cases h23 : c = 23
  · subst c
    exact grid_on_smaller_critical_plateau (c := 24) (by decide) (by decide) span_7_9_24
  by_cases h24 : c = 24
  · subst c
    exact grid_7_9_24
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) span_7_9_26
  by_cases h26 : c = 26
  · subst c
    exact grid_7_9_26
  omega
#print axioms grid_band_7_9_21_26
end RectangularH3.Binary
