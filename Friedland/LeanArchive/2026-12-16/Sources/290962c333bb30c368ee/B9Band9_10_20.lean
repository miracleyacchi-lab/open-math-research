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
theorem grid_band_9_9_10_20 {c : Nat} (h : Strict 9 9 c) (hlo : 10 ≤ c) (hhi : c ≤ 20) : GridSpan 9 9 c (expected 9 9 c) := by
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
  omega
#print axioms grid_band_9_9_10_20
end RectangularH3.Binary
