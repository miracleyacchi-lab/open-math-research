import Wave15VerifiedRoutes
import AxisGraphCoverage

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

def AxisCovered (a b c : ℕ) : Prop :=
  ∃ d q : ℕ, 3≤d ∧ deficit a b c=L a b+d ∧ 2≤q ∧ d*q≤L a b ∧
    c≤(expected a b c-c)*q

theorem grid_axis_covered {a b c : ℕ} (h : Strict a b c) (hc : AxisCovered a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hc with ⟨d,q,hd,hE,hq,hL,hc⟩
  exact AxisGraph.strict_grid h hd hE hq hL hc

structure AxisResidual : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterThree
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → GridSpan a b c (expected a b c)

theorem exact_iff_after_axis : H3Exact ↔ AxisResidual := by
  constructor
  · intro h
    have H := exact_iff_current.mp h
    exact ⟨H.short39,H.short70,H.shortEight,H.shortAbove,
      fun a b c hs hr hL hU h4 hS _ => H.near a b c hs hr hL hU h4 hS,
      fun a b c hs hr hL hS _ => H.long a b c hs hr hL hS⟩
  · intro h
    apply exact_iff_current.mpr
    refine ⟨h.short39,h.short70,h.shortEight,h.shortAbove,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS
      by_cases hA : AxisCovered a b c
      · exact grid_axis_covered hs hA
      · exact h.near a b c hs hr hL hU h4 hS hA
    · intro a b c hs hr hL hS
      by_cases hA : AxisCovered a b c
      · exact grid_axis_covered hs hA
      · exact h.long a b c hs hr hL hS hA

#print axioms grid_axis_covered
#print axioms exact_iff_after_axis
end RectangularH3.SubmissionWave15
