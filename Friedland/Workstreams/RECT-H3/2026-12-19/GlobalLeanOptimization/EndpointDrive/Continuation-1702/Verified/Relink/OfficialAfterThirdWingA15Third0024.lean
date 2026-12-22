import OfficialAfterThirdWingA15Second0004
import ThirdWingThinA15Part05
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdWingThinA15ThirdHit0024 : Scope := fun a b c =>
  a=15 ∧ 55≤b ∧ b≤57 ∧ c=a+b+1

theorem valid_third_wing_a15_third_0024 : Valid thirdWingThinA15ThirdHit0024 := by
  intro a b c _hs h
  rcases h with ⟨rfl, hl, hu, rfl⟩
  interval_cases b
  · exact wing_thin_15_55_actual
  · exact wing_thin_15_56_actual
  · exact wing_thin_15_57_actual

theorem official_after_third_wing_a15_third_ends_0024 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024) :=
  official_after_third_wing_a15_second_ends_0004.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a15_third_0024)).trans all_iff_ends)

#print axioms valid_third_wing_a15_third_0024
#print axioms official_after_third_wing_a15_third_ends_0024
end RectangularH3.Backwards107
