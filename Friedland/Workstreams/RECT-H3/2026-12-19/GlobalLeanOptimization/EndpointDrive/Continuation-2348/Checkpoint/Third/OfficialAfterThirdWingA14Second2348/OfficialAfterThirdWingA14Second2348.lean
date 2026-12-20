import OfficialAfterThirdWingA14First2329
import ThirdWingThinA14Part02
import ThirdWingThinA14Part03
import ThirdWingThinA14Part04
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingThinA14SecondHit2348 : Scope := fun a b c =>
  a=14 ∧ 58≤b ∧ b≤64 ∧ c=a+b+1

theorem valid_third_wing_a14_second_2348 : Valid thirdWingThinA14SecondHit2348 := by
  intro a b c hs h
  rcases h with ⟨rfl, hl, hu, rfl⟩
  interval_cases b
  · exact wing_thin_14_58_actual
  · exact wing_thin_14_59_actual
  · exact wing_thin_14_60_actual
  · exact wing_thin_14_61_actual
  · exact wing_thin_14_62_actual
  · exact wing_thin_14_63_actual
  · exact wing_thin_14_64_actual

theorem official_after_third_wing_a14_second_ends_2348 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) :=
  official_after_third_wing_a14_first_ends_2329.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a14_second_2348)).trans all_iff_ends)

#print axioms valid_third_wing_a14_second_2348
#print axioms official_after_third_wing_a14_second_ends_2348
end RectangularH3.Backwards107
