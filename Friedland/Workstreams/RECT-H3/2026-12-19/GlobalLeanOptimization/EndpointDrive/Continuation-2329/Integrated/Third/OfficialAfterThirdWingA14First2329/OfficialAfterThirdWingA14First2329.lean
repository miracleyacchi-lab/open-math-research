import OfficialAfterThirdWingG9Pure2305
import ThirdWingThinA14Part00
import ThirdWingThinA14Part01
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingThinA14FirstHit2329 : Scope := fun a b c =>
  a=14 ∧ 52≤b ∧ b≤57 ∧ c=a+b+1

theorem valid_third_wing_a14_first_2329 : Valid thirdWingThinA14FirstHit2329 := by
  intro a b c hs h
  rcases h with ⟨rfl, hl, hu, rfl⟩
  interval_cases b
  · exact wing_thin_14_52_actual
  · exact wing_thin_14_53_actual
  · exact wing_thin_14_54_actual
  · exact wing_thin_14_55_actual
  · exact wing_thin_14_56_actual
  · exact wing_thin_14_57_actual

theorem official_after_third_wing_a14_first_ends_2329 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) :=
  official_after_third_wing_g9_pure_ends_2305.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a14_first_2329)).trans all_iff_ends)

#print axioms valid_third_wing_a14_first_2329
#print axioms official_after_third_wing_a14_first_ends_2329
end RectangularH3.Backwards107
