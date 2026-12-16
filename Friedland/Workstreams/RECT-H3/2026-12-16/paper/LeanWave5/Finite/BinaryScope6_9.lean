import QuotientSound
import Plateau
import BinaryTangent
import NodalPlateau
import ShortEven
import ShortPlanes
import QuotGF2Data6_9_10
import QuotGF2Data6_9_11
import QuotGF2Data6_9_12
import QuotGF2Data6_9_13
import QuotGF2Data6_9_14
import QuotGF2Data6_9_15
import QuotGF2Data6_9_16
import QuotGF2Data6_9_17
import QuotGF2Data6_9_18
import QuotGF2Data6_9_20
import QuotGF2Data6_9_22
import QuotGF2Data6_9_23
import QuotGF2Data6_9_26
import QuotGF2Data6_9_28
import QuotGF2Data6_9_30
import QuotGF2Data6_9_33

namespace RectangularH3.Binary
private theorem quotient_span {d : QuotientBinary.Data} {a b c e r : Nat}
    (hpos : 0<a*b*c) (h₁ : QuotientBinary.checkOld d a b e r = true)
    (h₂ : QuotientBinary.checkProj d a b c e r = true) : ComplexSpan a b c r := by
  obtain ⟨x,y,z,hw⟩ := QuotientBinary.quotient_grid hpos h₁ h₂
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hw⟩

theorem all_grid_6_9 {c : Nat} (h : Strict 6 9 c) :
    GridSpan 6 9 c (expected 6 9 c) := by
  have hl := h.ordered₂
  have hu : c < 40 := h.upper
  by_cases h10 : c = 10
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_10_old QuotientBinary.Q6_9_10_proj
  by_cases h11 : c = 11
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_11_old QuotientBinary.Q6_9_11_proj
  by_cases h12 : c = 12
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_12_old QuotientBinary.Q6_9_12_proj
  by_cases h13 : c = 13
  · subst c
    exact ShortJoint.diagonal_grid (by decide) (by decide) (by decide) (by decide)
  by_cases h14 : c = 14
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_14_old QuotientBinary.Q6_9_14_proj
  by_cases h15 : c = 15
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_15_old QuotientBinary.Q6_9_15_proj
  by_cases h16 : c = 16
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_16_old QuotientBinary.Q6_9_16_proj
  by_cases h17 : c = 17
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_17_old QuotientBinary.Q6_9_17_proj
  by_cases h18 : c = 18
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_18_old QuotientBinary.Q6_9_18_proj
  by_cases h19 : c = 19
  · subst c
    exact grid_on_smaller_critical_plateau (c := 20) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_20_old QuotientBinary.Q6_9_20_proj)
  by_cases h20 : c = 20
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_20_old QuotientBinary.Q6_9_20_proj
  by_cases h21 : c = 21
  · subst c
    exact grid_on_smaller_critical_plateau (c := 22) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_22_old QuotientBinary.Q6_9_22_proj)
  by_cases h22 : c = 22
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_22_old QuotientBinary.Q6_9_22_proj
  by_cases h23 : c = 23
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_23_old QuotientBinary.Q6_9_23_proj
  by_cases h24 : c = 24
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_26_old QuotientBinary.Q6_9_26_proj)
  by_cases h25 : c = 25
  · subst c
    exact grid_on_smaller_critical_plateau (c := 26) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_26_old QuotientBinary.Q6_9_26_proj)
  by_cases h26 : c = 26
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_26_old QuotientBinary.Q6_9_26_proj
  by_cases h27 : c = 27
  · subst c
    exact grid_on_smaller_critical_plateau (c := 28) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_28_old QuotientBinary.Q6_9_28_proj)
  by_cases h28 : c = 28
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_28_old QuotientBinary.Q6_9_28_proj
  by_cases h29 : c = 29
  · subst c
    exact grid_on_smaller_critical_plateau (c := 30) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_30_old QuotientBinary.Q6_9_30_proj)
  by_cases h30 : c = 30
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_30_old QuotientBinary.Q6_9_30_proj
  by_cases h31 : c = 31
  · subst c
    exact grid_on_smaller_critical_plateau (c := 33) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_33_old QuotientBinary.Q6_9_33_proj)
  by_cases h32 : c = 32
  · subst c
    exact grid_on_smaller_critical_plateau (c := 33) (by decide) (by decide) (quotient_span (by decide) QuotientBinary.Q6_9_33_old QuotientBinary.Q6_9_33_proj)
  by_cases h33 : c = 33
  · subst c
    exact QuotientBinary.quotient_grid (by decide) QuotientBinary.Q6_9_33_old QuotientBinary.Q6_9_33_proj
  by_cases h34 : c = 34
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h35 : c = 35
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h36 : c = 36
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h37 : c = 37
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h38 : c = 38
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  by_cases h39 : c = 39
  · subst c
    exact Nodal.penultimate_grid h (by decide)
  omega
#print axioms all_grid_6_9
end RectangularH3.Binary
