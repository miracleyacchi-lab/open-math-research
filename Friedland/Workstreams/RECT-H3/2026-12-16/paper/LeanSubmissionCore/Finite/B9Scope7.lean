import QuotientSound
import Plateau
import NodalPlateau
import ShortEven
import ShortPlanes
import HighestSevenNine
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
import QuotGF2Data7_9_22
import QuotGF2Data7_9_24
import QuotGF2Data7_9_26
import QuotGF2Data7_9_28
import QuotGF2Data7_9_30
import QuotGF2Data7_9_32
import QuotGF2Data7_9_35
import QuotGF2Data7_9_37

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
private theorem grid_7_9_28 : GridSpan 7 9 28 (expected 7 9 28) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_28) (a := 7) (b := 9) (c := 28) (e := 21) (r := 42) (by decide) QuotientBinary.Q7_9_28_old QuotientBinary.Q7_9_28_proj
private theorem span_7_9_28 : SpanAt 7 9 28 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_28
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_7_9_30 : GridSpan 7 9 30 (expected 7 9 30) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_30) (a := 7) (b := 9) (c := 30) (e := 20) (r := 43) (by decide) QuotientBinary.Q7_9_30_old QuotientBinary.Q7_9_30_proj
private theorem span_7_9_30 : SpanAt 7 9 30 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_30
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_7_9_32 : GridSpan 7 9 32 (expected 7 9 32) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_32) (a := 7) (b := 9) (c := 32) (e := 19) (r := 44) (by decide) QuotientBinary.Q7_9_32_old QuotientBinary.Q7_9_32_proj
private theorem span_7_9_32 : SpanAt 7 9 32 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_32
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_7_9_35 : GridSpan 7 9 35 (expected 7 9 35) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_35) (a := 7) (b := 9) (c := 35) (e := 18) (r := 45) (by decide) QuotientBinary.Q7_9_35_old QuotientBinary.Q7_9_35_proj
private theorem span_7_9_35 : SpanAt 7 9 35 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_35
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_7_9_37 : GridSpan 7 9 37 (expected 7 9 37) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q7_9_37) (a := 7) (b := 9) (c := 37) (e := 17) (r := 46) (by decide) QuotientBinary.Q7_9_37_old QuotientBinary.Q7_9_37_proj
private theorem span_7_9_37 : SpanAt 7 9 37 := by
  obtain ⟨x,y,z,hw⟩ := grid_7_9_37
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem all_grid_7_9 {c : Nat} (h : Strict 7 9 c) : GridSpan 7 9 c (expected 7 9 c) := by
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
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) span_7_9_28
  by_cases h28 : c = 28
  · subst c
    exact grid_7_9_28
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) span_7_9_30
  by_cases h30 : c = 30
  · subst c
    exact grid_7_9_30
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 32) (by decide) (by decide) span_7_9_32
  by_cases h32 : c = 32
  · subst c
    exact grid_7_9_32
  by_cases h33 : c = 33
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) span_7_9_35
  by_cases h34 : c = 34
  · subst c
    exact grid_on_smaller_critical_plateau (c := 35) (by decide) (by decide) span_7_9_35
  by_cases h35 : c = 35
  · subst c
    exact grid_7_9_35
  by_cases h36 : c = 36
  · subst c
    exact grid_on_smaller_critical_plateau (c := 37) (by decide) (by decide) span_7_9_37
  by_cases h37 : c = 37
  · subst c
    exact grid_7_9_37
  by_cases h38 : c = 38
  · subst c
    exact QuotientBinary.grid_7_9_top_plateau (by decide) (by decide)
  by_cases h39 : c = 39
  · subst c
    exact QuotientBinary.grid_7_9_top_plateau (by decide) (by decide)
  by_cases h40 : c = 40
  · subst c
    exact QuotientBinary.grid_7_9_top_plateau (by decide) (by decide)
  by_cases h41 : c = 41
  · subst c
    exact QuotientBinary.grid_7_9_top_plateau (by decide) (by decide)
  by_cases h42 : c = 42
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h43 : c = 43
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h44 : c = 44
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h45 : c = 45
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h46 : c = 46
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h47 : c = 47
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_7_9
end RectangularH3.Binary
