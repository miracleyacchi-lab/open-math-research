import OfficialAfterThirdArchiveOutsideNext
import ArchiveWingConstructiveNext

namespace RectangularH3.Backwards107
theorem archiveWingConstructiveHit_valid_next : Valid archiveWingConstructiveHitNext := by
  intro a b c hs h
  exact archive_wing_constructive_grid_next hs h

theorem official_after_archive_wing_constructive_ends_next :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) :=
  official_after_third_archive_outside_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff archiveWingConstructiveHit_valid_next)).trans all_iff_ends)

#print axioms archiveWingConstructiveHit_valid_next
#print axioms official_after_archive_wing_constructive_ends_next
end RectangularH3.Backwards107
