import ReducedSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import RedGF2Data9_9_38
import RedGF2Data9_9_40
import RedGF2Data9_9_42
import RedGF2Data9_9_45
import RedGF2Data9_9_48
import RedGF2Data9_9_52

namespace RectangularH3.Binary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem grid_9_9_38 : GridSpan 9 9 38 (expected 9 9 38) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_38_red) (a := 9) (b := 9) (c := 38) (e := 24) (r := 57) (by decide) QuotientBinary.Q9_9_38_old QuotientBinary.Q9_9_38_parts QuotientBinary.Q9_9_38_proj
private theorem span_9_9_38 : SpanAt 9 9 38 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_38
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_40 : GridSpan 9 9 40 (expected 9 9 40) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_40_red) (a := 9) (b := 9) (c := 40) (e := 23) (r := 58) (by decide) QuotientBinary.Q9_9_40_old QuotientBinary.Q9_9_40_parts QuotientBinary.Q9_9_40_proj
private theorem span_9_9_40 : SpanAt 9 9 40 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_40
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_42 : GridSpan 9 9 42 (expected 9 9 42) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_42_red) (a := 9) (b := 9) (c := 42) (e := 22) (r := 59) (by decide) QuotientBinary.Q9_9_42_old QuotientBinary.Q9_9_42_parts QuotientBinary.Q9_9_42_proj
private theorem span_9_9_42 : SpanAt 9 9 42 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_42
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_45 : GridSpan 9 9 45 (expected 9 9 45) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_45_red) (a := 9) (b := 9) (c := 45) (e := 21) (r := 60) (by decide) QuotientBinary.Q9_9_45_old QuotientBinary.Q9_9_45_parts QuotientBinary.Q9_9_45_proj
private theorem span_9_9_45 : SpanAt 9 9 45 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_45
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_48 : GridSpan 9 9 48 (expected 9 9 48) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_48_red) (a := 9) (b := 9) (c := 48) (e := 20) (r := 61) (by decide) QuotientBinary.Q9_9_48_old QuotientBinary.Q9_9_48_parts QuotientBinary.Q9_9_48_proj
private theorem span_9_9_48 : SpanAt 9 9 48 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_48
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_52 : GridSpan 9 9 52 (expected 9 9 52) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_52_red) (a := 9) (b := 9) (c := 52) (e := 19) (r := 62) (by decide) QuotientBinary.Q9_9_52_old QuotientBinary.Q9_9_52_parts QuotientBinary.Q9_9_52_proj
private theorem span_9_9_52 : SpanAt 9 9 52 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_52
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem grid_band_9_9_36_52 {c : Nat} (h : Strict 9 9 c) (hlo : 36 ≤ c) (hhi : c ≤ 52) : GridSpan 9 9 c (expected 9 9 c) := by
  have hl := h.ordered₂
  have hu : c < 64 := h.upper
  by_cases h36 : c = 36
  · subst c
    exact grid_on_smaller_critical_plateau (c := 38) (by decide) (by decide) span_9_9_38
  by_cases h37 : c = 37
  · subst c
    exact grid_on_smaller_critical_plateau (c := 38) (by decide) (by decide) span_9_9_38
  by_cases h38 : c = 38
  · subst c
    exact grid_9_9_38
  by_cases h39 : c = 39
  · subst c
    exact grid_on_smaller_critical_plateau (c := 40) (by decide) (by decide) span_9_9_40
  by_cases h40 : c = 40
  · subst c
    exact grid_9_9_40
  by_cases h41 : c = 41
  · subst c
    exact grid_on_smaller_critical_plateau (c := 42) (by decide) (by decide) span_9_9_42
  by_cases h42 : c = 42
  · subst c
    exact grid_9_9_42
  by_cases h43 : c = 43
  · subst c
    exact grid_on_smaller_critical_plateau (c := 45) (by decide) (by decide) span_9_9_45
  by_cases h44 : c = 44
  · subst c
    exact grid_on_smaller_critical_plateau (c := 45) (by decide) (by decide) span_9_9_45
  by_cases h45 : c = 45
  · subst c
    exact grid_9_9_45
  by_cases h46 : c = 46
  · subst c
    exact grid_on_smaller_critical_plateau (c := 48) (by decide) (by decide) span_9_9_48
  by_cases h47 : c = 47
  · subst c
    exact grid_on_smaller_critical_plateau (c := 48) (by decide) (by decide) span_9_9_48
  by_cases h48 : c = 48
  · subst c
    exact grid_9_9_48
  by_cases h49 : c = 49
  · subst c
    exact grid_on_smaller_critical_plateau (c := 52) (by decide) (by decide) span_9_9_52
  by_cases h50 : c = 50
  · subst c
    exact grid_on_smaller_critical_plateau (c := 52) (by decide) (by decide) span_9_9_52
  by_cases h51 : c = 51
  · subst c
    exact grid_on_smaller_critical_plateau (c := 52) (by decide) (by decide) span_9_9_52
  by_cases h52 : c = 52
  · subst c
    exact grid_9_9_52
  omega
#print axioms grid_band_9_9_36_52
end RectangularH3.Binary
