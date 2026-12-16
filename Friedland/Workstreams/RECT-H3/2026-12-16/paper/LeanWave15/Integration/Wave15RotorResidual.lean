import Wave15AfterFourthEight
import MidRotorFrozen

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

structure FinalCheckpoint : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterFour
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    GridSpan a b c (expected a b c)

theorem exact_iff_final_checkpoint : H3Exact ↔ FinalCheckpoint := by
  constructor
  · intro h
    have H := exact_iff_checkpoint.mp h
    exact ⟨H.short39,H.short70,H.shortEight,H.shortAbove,H.near,
      fun a b c hs hr hc hS hA _ => H.long a b c hs hr hc hS hA⟩
  · intro h
    apply exact_iff_checkpoint.mpr
    refine ⟨h.short39,h.short70,h.shortEight,h.shortAbove,h.near,?_⟩
    intro a b c hs hr hc hS hA
    by_cases hF : Packet.Rotor.Frozen a b c
    · exact Packet.Rotor.grid_frozen hs hF
    · exact h.long a b c hs hr hc hS hA hF

#print axioms exact_iff_final_checkpoint
end RectangularH3.SubmissionWave15
