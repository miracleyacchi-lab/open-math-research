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
import QuotGF2Data8_9_22
import QuotGF2Data8_9_23
import QuotGF2Data8_9_25
import QuotGF2Data8_9_26
import QuotGF2Data8_9_28
import QuotGF2Data8_9_30
import QuotGF2Data8_9_31
import QuotGF2Data8_9_34
import QuotGF2Data8_9_36
import QuotGF2Data8_9_39
import QuotGF2Data8_9_41
import QuotGF2Data8_9_45
import QuotGF2Data8_9_48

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
private theorem grid_8_9_36 : GridSpan 8 9 36 (expected 8 9 36) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_36) (a := 8) (b := 9) (c := 36) (e := 21) (r := 51) (by decide) QuotientBinary.Q8_9_36_old QuotientBinary.Q8_9_36_proj
private theorem span_8_9_36 : SpanAt 8 9 36 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_36
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_39 : GridSpan 8 9 39 (expected 8 9 39) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_39) (a := 8) (b := 9) (c := 39) (e := 20) (r := 52) (by decide) QuotientBinary.Q8_9_39_old QuotientBinary.Q8_9_39_proj
private theorem span_8_9_39 : SpanAt 8 9 39 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_39
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_41 : GridSpan 8 9 41 (expected 8 9 41) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_41) (a := 8) (b := 9) (c := 41) (e := 19) (r := 53) (by decide) QuotientBinary.Q8_9_41_old QuotientBinary.Q8_9_41_proj
private theorem span_8_9_41 : SpanAt 8 9 41 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_41
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_45 : GridSpan 8 9 45 (expected 8 9 45) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_45) (a := 8) (b := 9) (c := 45) (e := 18) (r := 54) (by decide) QuotientBinary.Q8_9_45_old QuotientBinary.Q8_9_45_proj
private theorem span_8_9_45 : SpanAt 8 9 45 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_45
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_8_9_48 : GridSpan 8 9 48 (expected 8 9 48) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q8_9_48) (a := 8) (b := 9) (c := 48) (e := 17) (r := 55) (by decide) QuotientBinary.Q8_9_48_old QuotientBinary.Q8_9_48_proj
private theorem span_8_9_48 : SpanAt 8 9 48 := by
  obtain ⟨x,y,z,hw⟩ := grid_8_9_48
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem all_grid_8_9 {c : Nat} (h : Strict 8 9 c) : GridSpan 8 9 c (expected 8 9 c) := by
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
  by_cases h35 : c = 35
  · subst c
    exact grid_on_smaller_critical_plateau (c := 36) (by decide) (by decide) span_8_9_36
  by_cases h36 : c = 36
  · subst c
    exact grid_8_9_36
  by_cases h37 : c = 37
  · subst c
    exact grid_on_smaller_critical_plateau (c := 39) (by decide) (by decide) span_8_9_39
  by_cases h38 : c = 38
  · subst c
    exact grid_on_smaller_critical_plateau (c := 39) (by decide) (by decide) span_8_9_39
  by_cases h39 : c = 39
  · subst c
    exact grid_8_9_39
  by_cases h40 : c = 40
  · subst c
    exact grid_on_smaller_critical_plateau (c := 41) (by decide) (by decide) span_8_9_41
  by_cases h41 : c = 41
  · subst c
    exact grid_8_9_41
  by_cases h42 : c = 42
  · subst c
    exact grid_on_smaller_critical_plateau (c := 45) (by decide) (by decide) span_8_9_45
  by_cases h43 : c = 43
  · subst c
    exact grid_on_smaller_critical_plateau (c := 45) (by decide) (by decide) span_8_9_45
  by_cases h44 : c = 44
  · subst c
    exact grid_on_smaller_critical_plateau (c := 45) (by decide) (by decide) span_8_9_45
  by_cases h45 : c = 45
  · subst c
    exact grid_8_9_45
  by_cases h46 : c = 46
  · subst c
    exact grid_on_smaller_critical_plateau (c := 48) (by decide) (by decide) span_8_9_48
  by_cases h47 : c = 47
  · subst c
    exact grid_on_smaller_critical_plateau (c := 48) (by decide) (by decide) span_8_9_48
  by_cases h48 : c = 48
  · subst c
    exact grid_8_9_48
  by_cases h49 : c = 49
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h50 : c = 50
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h51 : c = 51
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h52 : c = 52
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h53 : c = 53
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h54 : c = 54
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h55 : c = 55
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_8_9
end RectangularH3.Binary
