import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotGF2Data7_9_10
import QuotGF2Data7_9_11
import QuotGF2Data7_9_12
import QuotGF2Data7_9_13
import QuotGF2Data7_9_14
import QuotGF2Data7_9_15
import QuotGF2Data7_9_16
import QuotGF2Data7_9_17
import QuotGF2Data7_9_18
import QuotGF2Data7_9_19
import QuotGF2Data7_9_21

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_7_9_10 : GridSpan 7 9 10 (expected 7 9 10) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_10) (a := 7) (b := 9) (c := 10) (e := 36) (r := 27) (by decide) QuotientBinary.Q7_9_10_old QuotientBinary.Q7_9_10_proj
private theorem grid_7_9_11 : GridSpan 7 9 11 (expected 7 9 11) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_11) (a := 7) (b := 9) (c := 11) (e := 35) (r := 28) (by decide) QuotientBinary.Q7_9_11_old QuotientBinary.Q7_9_11_proj
private theorem grid_7_9_12 : GridSpan 7 9 12 (expected 7 9 12) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_12) (a := 7) (b := 9) (c := 12) (e := 33) (r := 30) (by decide) QuotientBinary.Q7_9_12_old QuotientBinary.Q7_9_12_proj
private theorem grid_7_9_13 : GridSpan 7 9 13 (expected 7 9 13) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_13) (a := 7) (b := 9) (c := 13) (e := 32) (r := 31) (by decide) QuotientBinary.Q7_9_13_old QuotientBinary.Q7_9_13_proj
private theorem grid_7_9_14 : GridSpan 7 9 14 (expected 7 9 14) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_14) (a := 7) (b := 9) (c := 14) (e := 31) (r := 32) (by decide) QuotientBinary.Q7_9_14_old QuotientBinary.Q7_9_14_proj
private theorem grid_7_9_15 : GridSpan 7 9 15 (expected 7 9 15) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_15) (a := 7) (b := 9) (c := 15) (e := 30) (r := 33) (by decide) QuotientBinary.Q7_9_15_old QuotientBinary.Q7_9_15_proj
private theorem grid_7_9_16 : GridSpan 7 9 16 (expected 7 9 16) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_16) (a := 7) (b := 9) (c := 16) (e := 29) (r := 34) (by decide) QuotientBinary.Q7_9_16_old QuotientBinary.Q7_9_16_proj
private theorem grid_7_9_17 : GridSpan 7 9 17 (expected 7 9 17) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_17) (a := 7) (b := 9) (c := 17) (e := 28) (r := 35) (by decide) QuotientBinary.Q7_9_17_old QuotientBinary.Q7_9_17_proj
private theorem grid_7_9_18 : GridSpan 7 9 18 (expected 7 9 18) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_18) (a := 7) (b := 9) (c := 18) (e := 27) (r := 36) (by decide) QuotientBinary.Q7_9_18_old QuotientBinary.Q7_9_18_proj
private theorem grid_7_9_19 : GridSpan 7 9 19 (expected 7 9 19) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_19) (a := 7) (b := 9) (c := 19) (e := 26) (r := 37) (by decide) QuotientBinary.Q7_9_19_old QuotientBinary.Q7_9_19_proj
private theorem grid_7_9_21 : GridSpan 7 9 21 (expected 7 9 21) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_21) (a := 7) (b := 9) (c := 21) (e := 25) (r := 38) (by decide) QuotientBinary.Q7_9_21_old QuotientBinary.Q7_9_21_proj
private theorem span_7_9_21 : SpanAt 7 9 21 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_21
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_7_9_10_20 {c : Nat} (h : Strict 7 9 c) (hlo : 10 ≤ c) (hhi : c ≤ 20) : GridSpan 7 9 c (expected 7 9 c) := by
  have hl := h.ordered₂
  have hu : c < 48 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact grid_7_9_10
  by_cases h11 : c = 11
  · subst c
    exact grid_7_9_11
  by_cases h12 : c = 12
  · subst c
    exact grid_7_9_12
  by_cases h13 : c = 13
  · subst c
    exact grid_7_9_13
  by_cases h14 : c = 14
  · subst c
    exact grid_7_9_14
  by_cases h15 : c = 15
  · subst c
    exact grid_7_9_15
  by_cases h16 : c = 16
  · subst c
    exact grid_7_9_16
  by_cases h17 : c = 17
  · subst c
    exact grid_7_9_17
  by_cases h18 : c = 18
  · subst c
    exact grid_7_9_18
  by_cases h19 : c = 19
  · subst c
    exact grid_7_9_19
  by_cases h20 : c = 20
  · subst c
    exact grid_on_smaller_critical_plateau (c := 21) (by decide) (by decide) span_7_9_21
  omega
#print axioms grid_band_7_9_10_20
end RectangularH3.Binary
