import HigherWideSqrtScope1828
import Case3aScope0848
import BandPilotScope1624
import G29PilotScope1703
import Case3aD7LatestLive1104

namespace RectangularH3.Backwards107

private theorem live_after_1920 {P hit : Scope} {a b c : Nat}
    (h : P a b c ∧ Cap P a b c) (hn : ¬hit a b c) :
    afterHit P hit a b c ∧ Cap (afterHit P hit) a b c :=
  ⟨⟨h.1,h.2,hn⟩,fun hu hp => h.2 hu hp.1⟩

abbrev bothCheckedCuts1920 :=
  afterHit (afterHit scopeAfterA17FifthD9AndD71104 higherWideSqrtHit1828)
    sharedSpineCase3aHighHit0848

theorem band_live_after_both_1920 :
    bothCheckedCuts1920 13 13 95 ∧ Cap bothCheckedCuts1920 13 13 95 :=
  live_after_1920
    (live_after_1920 band_pilot_live_1624.2 (by unfold higherWideSqrtHit1828; decide +kernel))
    (by unfold sharedSpineCase3aHighHit0848; decide +kernel)

theorem d8_live_after_both_1920 :
    bothCheckedCuts1920 13 38 375 ∧ Cap bothCheckedCuts1920 13 38 375 :=
  live_after_1920
    (live_after_1920 case3a_d8_375_still_live_after_d7_1104 (by unfold higherWideSqrtHit1828; decide +kernel))
    (by unfold sharedSpineCase3aHighHit0848; decide +kernel)

theorem g29_live_after_both_1920 :
    bothCheckedCuts1920 25 47 75 ∧ Cap bothCheckedCuts1920 25 47 75 :=
  live_after_1920
    (live_after_1920 g29_pilot_live_1703.2 (by unfold higherWideSqrtHit1828; decide +kernel))
    (by unfold sharedSpineCase3aHighHit0848; decide +kernel)

#print axioms band_live_after_both_1920
#print axioms d8_live_after_both_1920
#print axioms g29_live_after_both_1920
end RectangularH3.Backwards107
