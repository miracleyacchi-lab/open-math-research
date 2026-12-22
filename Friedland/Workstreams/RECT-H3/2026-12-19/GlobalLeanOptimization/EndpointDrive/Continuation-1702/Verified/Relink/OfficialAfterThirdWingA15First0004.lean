import OfficialAfterThirdWingA14Second2348
import ThirdWingThinA15Part00
import ThirdWingThinA15Part01
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingThinA15FirstHit0004 : Scope := fun a b c =>
  a=15 ∧ (b=39 ∨ (41≤b ∧ b≤45)) ∧ c=a+b+1

theorem valid_third_wing_a15_first_0004 : Valid thirdWingThinA15FirstHit0004 := by
  intro a b c _hs h
  rcases h with ⟨rfl, hb, rfl⟩
  rcases hb with rfl | ⟨hl,hu⟩
  · exact wing_thin_15_39_actual
  · interval_cases b
    · exact wing_thin_15_41_actual
    · exact wing_thin_15_42_actual
    · exact wing_thin_15_43_actual
    · exact wing_thin_15_44_actual
    · exact wing_thin_15_45_actual

theorem official_after_third_wing_a15_first_ends_0004 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) :=
  official_after_third_wing_a14_second_ends_2348.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a15_first_0004)).trans all_iff_ends)

#print axioms valid_third_wing_a15_first_0004
#print axioms official_after_third_wing_a15_first_ends_0004
end RectangularH3.Backwards107
