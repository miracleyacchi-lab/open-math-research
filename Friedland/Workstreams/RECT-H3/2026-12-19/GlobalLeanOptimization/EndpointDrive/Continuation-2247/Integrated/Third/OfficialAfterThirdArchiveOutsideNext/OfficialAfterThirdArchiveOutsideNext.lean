import OfficialAfterThirdAllFour
import ThirdArchiveOutsideActualNext

namespace RectangularH3.Backwards107

/-- The literal outside arm of the historical Archive on the third gap. -/
def thirdArchiveOutsideHitNext : Scope := fun a b c =>
  c = a+b+1 ∧ (a=4 ∨ deficit a b c≤a+b-2+6)

theorem thirdArchiveOutsideHit_valid_next : Valid thirdArchiveOutsideHitNext := by
  intro a b c hs h
  rcases h with ⟨rfl, h⟩
  exact third_archive_outside_actual_next hs.first hs.ordered₁ h

theorem official_after_third_archive_outside_ends_next :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) :=
  official_after_all_third_four_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdArchiveOutsideHit_valid_next)).trans all_iff_ends)

#print axioms thirdArchiveOutsideHit_valid_next
#print axioms official_after_third_archive_outside_ends_next
end RectangularH3.Backwards107
