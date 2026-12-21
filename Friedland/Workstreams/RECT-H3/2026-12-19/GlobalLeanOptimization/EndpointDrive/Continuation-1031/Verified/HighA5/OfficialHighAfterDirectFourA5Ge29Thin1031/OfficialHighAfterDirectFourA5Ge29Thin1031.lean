import OfficialHighAfterDirectFour0959
import A5ActualWidthGe29Pending1015

namespace RectangularH3.Backwards107
open scoped Nat

/-- Exact original rank-Four gate on the entire large a=5 band. -/
def thirdA5Ge29ThinHit1031 : Scope := fun a b c =>
  a=5 ∧ c=a+b+1 ∧ 29≤b ∧ expected a b c=(a*(2*b+3))⌈/⌉4

theorem thirdA5Ge29Thin_valid_1031 : Valid thirdA5Ge29ThinHit1031 := by
  rintro a b c _ ⟨rfl,rfl,hb,hfour⟩
  exact a5_grid_ge29_thinB_pending1015 hb hfour

theorem official_high_after_direct_four_a5_ge29_thin_1031 :
    H3Exact ↔ Ends (afterHit
      (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
      thirdA5Ge29ThinHit1031) :=
  official_high_after_direct_four_0959.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdA5Ge29Thin_valid_1031)).trans all_iff_ends)

#print axioms thirdA5Ge29Thin_valid_1031
#print axioms official_high_after_direct_four_a5_ge29_thin_1031
end RectangularH3.Backwards107
