import Wave16RationalRoutes
import MidWave16Coverage

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

abbrev NearOpen : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c →
    GridSpan a b c (expected a b c)

abbrev LongOpen : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    GridSpan a b c (expected a b c)

structure AtlasResidual : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : NearOpen
  long : LongOpen

theorem exact_iff_atlas_residual : H3Exact ↔ AtlasResidual := by
  constructor
  · intro h
    have H := exact_iff_rational_residual.mp h
    exact ⟨H.small,H.above12,H.near,
      fun a b c hs hr hL hS hA hr' hF hT hR _ => H.long a b c hs hr hL hS hA hr' hF hT hR⟩
  · intro h
    apply exact_iff_rational_residual.mpr
    refine ⟨h.small,h.above12,h.near,?_⟩
    intro a b c hs hr hL hS hA hr' hF hT hR
    by_cases hM : MidWave16.Covered a b c
    · exact MidWave16.grid_covered hs hM
    · exact h.long a b c hs hr hL hS hA hr' hF hT hR hM

#print axioms exact_iff_atlas_residual
end RectangularH3.SubmissionWave16
