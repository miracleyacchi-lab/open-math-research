import OfficialAfterThirdWideNonFour
import ThirdDirectFourActualGridNext
namespace RectangularH3.Backwards107
open scoped Nat

def thirdDirectFourHitNext : Scope := fun a b c =>
  c=a+b+1 ∧ 6≤a ∧ 17≤b ∧ expected a b c=(a*(2*b+3))⌈/⌉4

theorem thirdDirectFourHit_valid : Valid thirdDirectFourHitNext := by
  intro a b c _ h
  exact third_direct_four_actual_grid_next h

theorem official_after_third_wide_and_direct_four_ends :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) :=
  official_after_archive_binary_and_third_wide_non_four_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdDirectFourHit_valid)).trans all_iff_ends)

#print axioms thirdDirectFourHit_valid
#print axioms official_after_third_wide_and_direct_four_ends
end RectangularH3.Backwards107
