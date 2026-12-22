import OfficialAfterSpareSixOne
import ThirdG9PureActualNext

namespace RectangularH3.Backwards107

def thirdG9PureHitNext : Scope := fun a b c =>
  (a,b,c) = (13,90,104) ∨ (a,b,c) = (13,91,105)

theorem thirdG9PureHit_valid : Valid thirdG9PureHitNext := by
  intro a b c _ h
  rcases h with h | h
  · cases h
    exact EarlyTransport46.g9Pure13_90_actual_grid_next
  · cases h
    exact EarlyTransport46.g9Pure13_91_actual_grid_next

theorem official_after_spare_six_one_and_g9_pure_ends :
    H3Exact ↔ Ends (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) :=
  official_after_spare_and_six_one_ends.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdG9PureHit_valid)).trans all_iff_ends)

#print axioms official_after_spare_six_one_and_g9_pure_ends
end RectangularH3.Backwards107
