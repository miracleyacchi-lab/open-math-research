import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import FastGF2Data8_9_10
import FastGF2Data8_9_11
import FastGF2Data8_9_12
import FastGF2Data8_9_13
import FastGF2Data8_9_14
import FastGF2Data8_9_16
import FastGF2Data8_9_17
import FastGF2Data8_9_18
import FastGF2Data8_9_19
import QuotGF2Data8_9_21

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_8_9_10 : GridSpan 8 9 10 (expected 8 9 10) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_10_verified
private theorem grid_8_9_11 : GridSpan 8 9 11 (expected 8 9 11) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_11_verified
private theorem grid_8_9_12 : GridSpan 8 9 12 (expected 8 9 12) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_12_verified
private theorem grid_8_9_13 : GridSpan 8 9 13 (expected 8 9 13) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_13_verified
private theorem grid_8_9_14 : GridSpan 8 9 14 (expected 8 9 14) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_14_verified
private theorem grid_8_9_16 : GridSpan 8 9 16 (expected 8 9 16) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_16_verified
private theorem grid_8_9_17 : GridSpan 8 9 17 (expected 8 9 17) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_17_verified
private theorem grid_8_9_18 : GridSpan 8 9 18 (expected 8 9 18) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_18_verified
private theorem grid_8_9_19 : GridSpan 8 9 19 (expected 8 9 19) :=
  FastBinary.binary_grid (by decide) FastBinary.F8_9_19_verified
private theorem grid_8_9_21 : GridSpan 8 9 21 (expected 8 9 21) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_21) (a := 8) (b := 9) (c := 21) (e := 30) (r := 42) (by decide) QuotientBinary.Q8_9_21_old QuotientBinary.Q8_9_21_proj
private theorem span_8_9_21 : SpanAt 8 9 21 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_21
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_8_9_10_20 {c : Nat} (h : Strict 8 9 c) (hlo : 10 ≤ c) (hhi : c ≤ 20) : GridSpan 8 9 c (expected 8 9 c) := by
  have hl := h.ordered₂
  have hu : c < 56 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact grid_8_9_10
  by_cases h11 : c = 11
  · subst c
    exact grid_8_9_11
  by_cases h12 : c = 12
  · subst c
    exact grid_8_9_12
  by_cases h13 : c = 13
  · subst c
    exact grid_8_9_13
  by_cases h14 : c = 14
  · subst c
    exact grid_8_9_14
  by_cases h15 : c = 15
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h16 : c = 16
  · subst c
    exact grid_8_9_16
  by_cases h17 : c = 17
  · subst c
    exact grid_8_9_17
  by_cases h18 : c = 18
  · subst c
    exact grid_8_9_18
  by_cases h19 : c = 19
  · subst c
    exact grid_8_9_19
  by_cases h20 : c = 20
  · subst c
    exact grid_on_smaller_critical_plateau (c := 21) (by decide) (by decide) span_8_9_21
  omega
#print axioms grid_band_8_9_10_20
end RectangularH3.Binary
