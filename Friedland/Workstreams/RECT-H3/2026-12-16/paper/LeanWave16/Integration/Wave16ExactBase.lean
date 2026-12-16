import Wave16ShortBands
import Wave15LatestRoutes

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

abbrev NearResidual : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → GridSpan a b c (expected a b c)

abbrev LongResidual : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    GridSpan a b c (expected a b c)

structure ExactBase : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : NearResidual
  long : LongResidual

theorem exact_iff_base : H3Exact ↔ ExactBase := by
  constructor
  · intro h
    have H := exact_iff_wave15_ready.mp h
    exact ⟨small_of_exact h,
      seeds_of_short (fun a b c hs _ => exact_iff_grid.mp h a b c hs), H.near,H.long⟩
  · intro h
    apply exact_iff_wave15_ready.mpr
    have fullShort :=
      SubmissionWave10.short_of_low_and_seeds
        (fun a b c ha hs hc => short_of_bands h.small ha hs hc) h.above12
    exact ⟨h.small.s39,h.small.s70,discharge_8_24_27 h.small.s8,
      seeds_of_short fullShort,h.near,h.long⟩

#print axioms exact_iff_base
end RectangularH3.SubmissionWave16
