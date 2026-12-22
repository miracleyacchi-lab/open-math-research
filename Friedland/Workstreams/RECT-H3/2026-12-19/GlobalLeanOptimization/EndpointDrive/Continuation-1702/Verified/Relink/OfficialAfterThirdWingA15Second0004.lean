import OfficialAfterThirdWingA15First0004
import ThirdWingThinA15Part02
import ThirdWingThinA15Part03
import ThirdWingThinA15Part04
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdWingThinA15SecondHit0004 : Scope := fun a b c =>
  a=15 ∧ 46≤b ∧ b≤54 ∧ c=a+b+1

theorem valid_third_wing_a15_second_0004 : Valid thirdWingThinA15SecondHit0004 := by
  intro a b c _hs h
  rcases h with ⟨rfl, hl, hu, rfl⟩
  interval_cases b
  · exact wing_thin_15_46_actual
  · exact wing_thin_15_47_actual
  · exact wing_thin_15_48_actual
  · exact wing_thin_15_49_actual
  · exact wing_thin_15_50_actual
  · exact wing_thin_15_51_actual
  · exact wing_thin_15_52_actual
  · exact wing_thin_15_53_actual
  · exact wing_thin_15_54_actual

theorem official_after_third_wing_a15_second_ends_0004 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) :=
  official_after_third_wing_a15_first_ends_0004.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a15_second_0004)).trans all_iff_ends)

#print axioms valid_third_wing_a15_second_0004
#print axioms official_after_third_wing_a15_second_ends_0004
end RectangularH3.Backwards107
