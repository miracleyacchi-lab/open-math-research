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
import QuotGF2Data9_9_28
import QuotGF2Data9_9_30
import QuotGF2Data9_9_32
import QuotGF2Data9_9_33
import QuotGF2Data9_9_35
import QuotGF2Data9_9_38
import QuotGF2Data9_9_40
import QuotGF2Data9_9_42
import QuotGF2Data9_9_45
import QuotGF2Data9_9_48
import QuotGF2Data9_9_52
import QuotGF2Data9_9_56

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
private theorem grid_9_9_38 : GridSpan 9 9 38 (expected 9 9 38) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_38) (a := 9) (b := 9) (c := 38) (e := 24) (r := 57) (by decide) QuotientBinary.Q9_9_38_old QuotientBinary.Q9_9_38_proj
private theorem span_9_9_38 : SpanAt 9 9 38 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_38
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_40 : GridSpan 9 9 40 (expected 9 9 40) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_40) (a := 9) (b := 9) (c := 40) (e := 23) (r := 58) (by decide) QuotientBinary.Q9_9_40_old QuotientBinary.Q9_9_40_proj
private theorem span_9_9_40 : SpanAt 9 9 40 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_40
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_42 : GridSpan 9 9 42 (expected 9 9 42) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_42) (a := 9) (b := 9) (c := 42) (e := 22) (r := 59) (by decide) QuotientBinary.Q9_9_42_old QuotientBinary.Q9_9_42_proj
private theorem span_9_9_42 : SpanAt 9 9 42 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_42
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_45 : GridSpan 9 9 45 (expected 9 9 45) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_45) (a := 9) (b := 9) (c := 45) (e := 21) (r := 60) (by decide) QuotientBinary.Q9_9_45_old QuotientBinary.Q9_9_45_proj
private theorem span_9_9_45 : SpanAt 9 9 45 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_45
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_48 : GridSpan 9 9 48 (expected 9 9 48) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_48) (a := 9) (b := 9) (c := 48) (e := 20) (r := 61) (by decide) QuotientBinary.Q9_9_48_old QuotientBinary.Q9_9_48_proj
private theorem span_9_9_48 : SpanAt 9 9 48 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_48
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_52 : GridSpan 9 9 52 (expected 9 9 52) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_52) (a := 9) (b := 9) (c := 52) (e := 19) (r := 62) (by decide) QuotientBinary.Q9_9_52_old QuotientBinary.Q9_9_52_proj
private theorem span_9_9_52 : SpanAt 9 9 52 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_52
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
private theorem grid_9_9_56 : GridSpan 9 9 56 (expected 9 9 56) :=
  QuotientBinary.quotient_grid (d := QuotientBinary.Q9_9_56) (a := 9) (b := 9) (c := 56) (e := 18) (r := 63) (by decide) QuotientBinary.Q9_9_56_old QuotientBinary.Q9_9_56_proj
private theorem span_9_9_56 : SpanAt 9 9 56 := by
  obtain ⟨x,y,z,hw⟩ := grid_9_9_56
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩
theorem all_grid_9_9 {c : Nat} (h : Strict 9 9 c) : GridSpan 9 9 c (expected 9 9 c) := by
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
  by_cases h53 : c = 53
  · subst c
    exact grid_on_smaller_critical_plateau (c := 56) (by decide) (by decide) span_9_9_56
  by_cases h54 : c = 54
  · subst c
    exact grid_on_smaller_critical_plateau (c := 56) (by decide) (by decide) span_9_9_56
  by_cases h55 : c = 55
  · subst c
    exact grid_on_smaller_critical_plateau (c := 56) (by decide) (by decide) span_9_9_56
  by_cases h56 : c = 56
  · subst c
    exact grid_9_9_56
  by_cases h57 : c = 57
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h58 : c = 58
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h59 : c = 59
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h60 : c = 60
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h61 : c = 61
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h62 : c = 62
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h63 : c = 63
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_9_9
end RectangularH3.Binary
