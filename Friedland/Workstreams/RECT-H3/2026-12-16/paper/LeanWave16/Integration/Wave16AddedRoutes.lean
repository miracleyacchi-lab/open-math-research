import Wave16AtlasRoutes
import AxisPivotGrid
import MidFlowCoverage

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

def PivotCovered (a b c : ℕ) : Prop :=
  ∃ d q : ℕ, 3≤d ∧ 3≤q ∧ deficit a b c=L a b+d ∧ L a b=d*q+1

theorem grid_pivot_covered {a b c : ℕ} (hs : Strict a b c) (h : PivotCovered a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨d,q,hd,hq,hE,hL⟩ := h
  exact AxisGraph.Pivot.strict_pivot hs hE hd hq hL

abbrev NearFinal : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    GridSpan a b c (expected a b c)

abbrev LongFinal : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    GridSpan a b c (expected a b c)

structure AddedResidual : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : NearFinal
  long : LongFinal

theorem exact_iff_added_residual : H3Exact ↔ AddedResidual := by
  constructor
  · intro h
    have H := exact_iff_atlas_residual.mp h
    exact ⟨H.small,H.above12,
      fun a b c hs hr hL hU h4 hS hA hF hR _ =>
        H.near a b c hs hr hL hU h4 hS hA hF hR,
      fun a b c hs hr hL hS hA hr' hF hT hR hM _ _ =>
        H.long a b c hs hr hL hS hA hr' hF hT hR hM⟩
  · intro h
    apply exact_iff_atlas_residual.mpr
    refine ⟨h.small,h.above12,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA hF hR
      by_cases hp : PivotCovered a b c
      · exact grid_pivot_covered hs hp
      · exact h.near a b c hs hr hL hU h4 hS hA hF hR hp
    · intro a b c hs hr hL hS hA hr' hF hT hR hM
      by_cases hp : PivotCovered a b c
      · exact grid_pivot_covered hs hp
      by_cases ht : MidWave16.Additional a b c
      · exact MidWave16.grid_additional hs ht
      · exact h.long a b c hs hr hL hS hA hr' hF hT hR hM hp ht

#print axioms grid_pivot_covered
#print axioms exact_iff_added_residual
end RectangularH3.SubmissionWave16
