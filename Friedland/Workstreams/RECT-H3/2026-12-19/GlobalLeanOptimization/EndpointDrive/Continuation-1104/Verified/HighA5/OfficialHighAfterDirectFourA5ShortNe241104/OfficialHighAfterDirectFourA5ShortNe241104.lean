import OfficialHighAfterDirectFourA5Ge29Thin1031
import A5ActualWidthShortNe241104

namespace RectangularH3.Backwards107
open scoped Nat

def thirdA5ShortNe24Hit1104 : Scope := fun a b c =>
  a=5 ∧ c=a+b+1 ∧ b≤28 ∧ b≠24 ∧ expected a b c=(a*(2*b+3))⌈/⌉4

theorem thirdA5ShortNe24_valid_1104 : Valid thirdA5ShortNe24Hit1104 := by
  rintro a b c _ ⟨rfl,rfl,hshort,hne,hfour⟩
  exact a5_grid_short_ne24_1104 hshort hne hfour

/-- Keeps DirectFour, the entire high Case 3a cut and the A5≥29 cut. -/
theorem official_high_after_direct_four_a5_short_ne24_1104 :
    H3Exact ↔ Ends (afterHit
      (afterHit (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
        thirdA5Ge29ThinHit1031) thirdA5ShortNe24Hit1104) :=
  official_high_after_direct_four_a5_ge29_thin_1031.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdA5ShortNe24_valid_1104)).trans all_iff_ends)

#print axioms thirdA5ShortNe24_valid_1104
#print axioms official_high_after_direct_four_a5_short_ne24_1104
end RectangularH3.Backwards107
