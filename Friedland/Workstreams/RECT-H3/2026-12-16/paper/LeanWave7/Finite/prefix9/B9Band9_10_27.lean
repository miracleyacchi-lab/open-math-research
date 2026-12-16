import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import FastGF2Data9_9_10
import FastGF2Data9_9_11
import FastGF2Data9_9_12
import FastGF2Data9_9_13
import FastGF2Data9_9_14
import FastGF2Data9_9_15
import FastGF2Data9_9_16
import FastGF2Data9_9_17
import FastGF2Data9_9_18
import FastGF2Data9_9_19
import FastGF2Data9_9_20
import QuotGF2Data9_9_21
import QuotGF2Data9_9_22
import QuotGF2Data9_9_23
import QuotGF2Data9_9_24
import QuotGF2Data9_9_25
import QuotGF2Data9_9_27

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_9_9_10 : GridSpan 9 9 10 (expected 9 9 10) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_10_verified
private theorem grid_9_9_11 : GridSpan 9 9 11 (expected 9 9 11) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_11_verified
private theorem grid_9_9_12 : GridSpan 9 9 12 (expected 9 9 12) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_12_verified
private theorem grid_9_9_13 : GridSpan 9 9 13 (expected 9 9 13) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_13_verified
private theorem grid_9_9_14 : GridSpan 9 9 14 (expected 9 9 14) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_14_verified
private theorem grid_9_9_15 : GridSpan 9 9 15 (expected 9 9 15) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_15_verified
private theorem grid_9_9_16 : GridSpan 9 9 16 (expected 9 9 16) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_16_verified
private theorem grid_9_9_17 : GridSpan 9 9 17 (expected 9 9 17) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_17_verified
private theorem grid_9_9_18 : GridSpan 9 9 18 (expected 9 9 18) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_18_verified
private theorem grid_9_9_19 : GridSpan 9 9 19 (expected 9 9 19) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_19_verified
private theorem grid_9_9_20 : GridSpan 9 9 20 (expected 9 9 20) :=
  FastBinary.binary_grid (by decide) FastBinary.F9_9_20_verified
private theorem grid_9_9_21 : GridSpan 9 9 21 (expected 9 9 21) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_21) (a := 9) (b := 9) (c := 21) (e := 35) (r := 46) (by decide) QuotientBinary.Q9_9_21_old QuotientBinary.Q9_9_21_proj
private theorem grid_9_9_22 : GridSpan 9 9 22 (expected 9 9 22) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_22) (a := 9) (b := 9) (c := 22) (e := 34) (r := 47) (by decide) QuotientBinary.Q9_9_22_old QuotientBinary.Q9_9_22_proj
private theorem grid_9_9_23 : GridSpan 9 9 23 (expected 9 9 23) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_23) (a := 9) (b := 9) (c := 23) (e := 33) (r := 48) (by decide) QuotientBinary.Q9_9_23_old QuotientBinary.Q9_9_23_proj
private theorem grid_9_9_24 : GridSpan 9 9 24 (expected 9 9 24) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_24) (a := 9) (b := 9) (c := 24) (e := 32) (r := 49) (by decide) QuotientBinary.Q9_9_24_old QuotientBinary.Q9_9_24_proj
private theorem grid_9_9_25 : GridSpan 9 9 25 (expected 9 9 25) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_25) (a := 9) (b := 9) (c := 25) (e := 31) (r := 50) (by decide) QuotientBinary.Q9_9_25_old QuotientBinary.Q9_9_25_proj
private theorem grid_9_9_27 : GridSpan 9 9 27 (expected 9 9 27) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_27) (a := 9) (b := 9) (c := 27) (e := 30) (r := 51) (by decide) QuotientBinary.Q9_9_27_old QuotientBinary.Q9_9_27_proj
private theorem span_9_9_27 : SpanAt 9 9 27 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_27
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_9_9_10_27 {c : Nat} (h : Strict 9 9 c) (hlo : 10 ≤ c) (hhi : c ≤ 27) : GridSpan 9 9 c (expected 9 9 c) := by
  have hl := h.ordered₂
  have hu : c < 64 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact grid_9_9_10
  by_cases h11 : c = 11
  · subst c
    exact grid_9_9_11
  by_cases h12 : c = 12
  · subst c
    exact grid_9_9_12
  by_cases h13 : c = 13
  · subst c
    exact grid_9_9_13
  by_cases h14 : c = 14
  · subst c
    exact grid_9_9_14
  by_cases h15 : c = 15
  · subst c
    exact grid_9_9_15
  by_cases h16 : c = 16
  · subst c
    exact grid_9_9_16
  by_cases h17 : c = 17
  · subst c
    exact grid_9_9_17
  by_cases h18 : c = 18
  · subst c
    exact grid_9_9_18
  by_cases h19 : c = 19
  · subst c
    exact grid_9_9_19
  by_cases h20 : c = 20
  · subst c
    exact grid_9_9_20
  by_cases h21 : c = 21
  · subst c
    exact grid_9_9_21
  by_cases h22 : c = 22
  · subst c
    exact grid_9_9_22
  by_cases h23 : c = 23
  · subst c
    exact grid_9_9_23
  by_cases h24 : c = 24
  · subst c
    exact grid_9_9_24
  by_cases h25 : c = 25
  · subst c
    exact grid_9_9_25
  by_cases h26 : c = 26
  · subst c
    exact grid_on_smaller_critical_plateau (c := 27) (by decide) (by decide) span_9_9_27
  by_cases h27 : c = 27
  · subst c
    exact grid_9_9_27
  omega
#print axioms grid_band_9_9_10_27
end RectangularH3.Binary
