import ReducedSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotGF2Data9_9_28
import QuotGF2Data9_9_30
import QuotGF2Data9_9_32
import QuotGF2Data9_9_33
import QuotGF2Data9_9_35

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_9_9_28 : GridSpan 9 9 28 (expected 9 9 28) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_28) (a := 9) (b := 9) (c := 28) (e := 29) (r := 52) (by decide) QuotientBinary.Q9_9_28_old QuotientBinary.Q9_9_28_proj
private theorem grid_9_9_30 : GridSpan 9 9 30 (expected 9 9 30) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_30) (a := 9) (b := 9) (c := 30) (e := 28) (r := 53) (by decide) QuotientBinary.Q9_9_30_old QuotientBinary.Q9_9_30_proj
private theorem span_9_9_30 : SpanAt 9 9 30 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_30
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_32 : GridSpan 9 9 32 (expected 9 9 32) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_32) (a := 9) (b := 9) (c := 32) (e := 27) (r := 54) (by decide) QuotientBinary.Q9_9_32_old QuotientBinary.Q9_9_32_proj
private theorem span_9_9_32 : SpanAt 9 9 32 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_32
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_33 : GridSpan 9 9 33 (expected 9 9 33) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_33) (a := 9) (b := 9) (c := 33) (e := 26) (r := 55) (by decide) QuotientBinary.Q9_9_33_old QuotientBinary.Q9_9_33_proj
private theorem grid_9_9_35 : GridSpan 9 9 35 (expected 9 9 35) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_35) (a := 9) (b := 9) (c := 35) (e := 25) (r := 56) (by decide) QuotientBinary.Q9_9_35_old QuotientBinary.Q9_9_35_proj
private theorem span_9_9_35 : SpanAt 9 9 35 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_35
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_9_9_28_35 {c : Nat} (h : Strict 9 9 c) (hlo : 28 ≤ c) (hhi : c ≤ 35) : GridSpan 9 9 c (expected 9 9 c) := by
  have hl := h.ordered₂
  have hu : c < 64 := h.upper
  by_cases h28 : c = 28
  · subst c
    exact grid_9_9_28
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) span_9_9_30
  by_cases h30 : c = 30
  · subst c
    exact grid_9_9_30
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 32) (by decide) (by decide) span_9_9_32
  by_cases h32 : c = 32
  · subst c
    exact grid_9_9_32
  by_cases h33 : c = 33
  · subst c
    exact grid_9_9_33
  by_cases h34 : c = 34
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) span_9_9_35
  by_cases h35 : c = 35
  · subst c
    exact grid_9_9_35
  omega
#print axioms grid_band_9_9_28_35
end RectangularH3.Binary
