import OfficialAfterCenteredAndBandCheap0158
namespace RectangularH3.Backwards107
/-- Every remaining strict input already covered by the accepted Pencil
or Spare construction. No width, third-axis, or branch restriction is
needed by either geometric endpoint. -/
def allPencilSpareHit0243 : Scope := fun a b c =>
  ShortPencil.Wide.Certified a b c ∨
    (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
      Packet.Multi.Spare.Slice b a c (expected a b c))

theorem allPencilSpareHit_valid_0243 : Valid allPencilSpareHit0243 := by
  intro a b c hs hh
  rcases hh with hp | hs'
  · exact ShortPencil.Wide.certified_grid hp
  · exact Packet.Multi.Spare.grid_slice hs hs'

theorem official_after_all_pencil_spare_ends_0243 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024) centeredSevenPairedHit0115) bandCheapHit0158) allPencilSpareHit0243) :=
  official_after_centered_and_band_cheap_ends_0158.trans
    ((all_iff_ends.symm.trans (afterHit_iff allPencilSpareHit_valid_0243)).trans all_iff_ends)

#print axioms allPencilSpareHit_valid_0243
#print axioms official_after_all_pencil_spare_ends_0243
end RectangularH3.Backwards107
