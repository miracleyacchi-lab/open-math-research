import OfficialAfterG9Pure
import BinaryThird9919108

namespace RectangularH3.Backwards107

def thirdArchiveBinaryHitNext : Scope := fun a b c => (a,b,c) = (9,9,19)

theorem thirdArchiveBinaryHit_valid : Valid thirdArchiveBinaryHitNext := by
  intro a b c _ h
  cases h
  exact Binary.grid_third_9_9_108

theorem official_after_g9_and_archive_binary_ends :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext) :=
  official_after_spare_six_one_and_g9_pure_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdArchiveBinaryHit_valid)).trans all_iff_ends)

set_option maxRecDepth 30000 in
theorem archive_binary_outside_screens :
    ¬ finiteNegative387HitNext 9 9 19 ∧ ¬ thirdMatchingResidueHitNext 9 9 19 ∧
    ¬ thirdPencilHitNext 9 9 19 ∧ ¬ thirdSpareOwnerHitNext 9 9 19 := by
  unfold finiteNegative387HitNext thirdMatchingResidueHitNext thirdPencilHitNext thirdSpareOwnerHitNext
  unfold Packet.Multi.Spare.Slice
  decide +kernel

#print axioms official_after_g9_and_archive_binary_ends
#print axioms archive_binary_outside_screens
end RectangularH3.Backwards107
