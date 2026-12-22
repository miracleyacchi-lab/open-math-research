import OfficialAfterThirdDirectFour
import ThirdFourAllAxisActualNext
namespace RectangularH3.Backwards107
open scoped Nat

/-- All of the rank equality branch, plus the independently recovered
whole a=4 axis on the third gap. -/
def thirdAllFourHitNext : Scope := fun a b c =>
  c=a+b+1 ∧ (a=4 ∨ expected a b c=(a*(2*b+3))⌈/⌉4)

theorem thirdAllFourHit_valid : Valid thirdAllFourHitNext := by
  intro a b c hs h
  rcases h with ⟨rfl,rfl|he⟩
  · exact third_gap_axis4_actual_next hs.ordered₁
  · exact third_four_all_axes_actual_next hs.first hs.ordered₁ ⟨rfl,he⟩

theorem official_after_all_third_four_ends :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) :=
  official_after_third_wide_and_direct_four_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdAllFourHit_valid)).trans all_iff_ends)

#print axioms thirdAllFourHit_valid
#print axioms official_after_all_third_four_ends
end RectangularH3.Backwards107
