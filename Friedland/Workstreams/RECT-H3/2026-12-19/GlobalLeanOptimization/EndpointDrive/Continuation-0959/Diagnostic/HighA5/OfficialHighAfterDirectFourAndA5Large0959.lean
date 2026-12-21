import OfficialHighAfterDirectFour0959
import ThirdFiveGridAssembly103
import ThirdCanonicalActualPacketWidth103

namespace RectangularH3.Backwards107
open scoped Nat

/-- Only the large a=5 rank-equality branch. Neither the short packet library
nor the a=4 axis of AllFour is imported. -/
def thirdA5LargeFourHit0959 : Scope := fun a b c =>
  a = 5 ∧ c = a+b+1 ∧ 29 ≤ b ∧ expected a b c = (a*(2*b+3))⌈/⌉4

theorem thirdA5LargeFourHit_valid_0959 : Valid thirdA5LargeFourHit0959 := by
  rintro a b c _ ⟨rfl,rfl,hb,hfour⟩
  exact EarlyTransport46.third_five_grid_assembly103 hb hfour
    (fun ha M roster d Q w plan bm ct hfull hc hs hk hx =>
      EarlyTransport46.grid_of_actual_width_canonical_plan103
        ha M roster d Q w plan bm ct hfull hc hs hk hx)

theorem official_high_after_direct_four_and_a5_large_0959 :
    H3Exact ↔ Ends (afterHit
      (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
      thirdA5LargeFourHit0959) :=
  official_high_after_direct_four_0959.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdA5LargeFourHit_valid_0959)).trans all_iff_ends)

#print axioms thirdA5LargeFourHit_valid_0959
#print axioms official_high_after_direct_four_and_a5_large_0959

end RectangularH3.Backwards107
