import OfficialAfterCenteredSevenWidths0115

namespace RectangularH3.Backwards107

/-- Strict late inputs already proved by a literal Pencil or Spare witness.
This uses neither a new finite rank certificate nor a third-gap equality. -/
def bandCheapHit0158 : Scope := fun a b c =>
  a+b+3≤c ∧ (ShortPencil.Wide.Certified a b c ∨
    (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
      Packet.Multi.Spare.Slice b a c (expected a b c)))

theorem bandCheapHit_valid_0158 : Valid bandCheapHit0158 := by
  intro a b c hs hh
  rcases hh.2 with hp|hs'
  · exact ShortPencil.Wide.certified_grid hp
  · exact Packet.Multi.Spare.grid_slice hs hs'

theorem official_after_centered_and_band_cheap_ends_0158 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024) centeredSevenPairedHit0115) bandCheapHit0158) :=
  official_after_centered_seven_paired_ends_0115.trans
    ((all_iff_ends.symm.trans (afterHit_iff bandCheapHit_valid_0158)).trans all_iff_ends)

#print axioms bandCheapHit_valid_0158
#print axioms official_after_centered_and_band_cheap_ends_0158
end RectangularH3.Backwards107
