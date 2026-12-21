import OfficialHighAfterDirectFour0959
import A5ActualWidthThinB1015

namespace RectangularH3.Backwards107
open scoped Nat

def thirdA5Ge40ThinHit1015 : Scope := fun a b c =>
  a=5 ∧ c=a+b+1 ∧ 40≤b ∧ expected a b c=(a*(2*b+3))⌈/⌉4

theorem thirdA5Ge40ThinB_valid_1015 : Valid thirdA5Ge40ThinHit1015 := by
  rintro a b c _ ⟨rfl,rfl,hb,hf⟩
  exact a5_grid_ge40_thinB_1015 hb hf

theorem official_high_after_direct_four_a5_thinB_1015 :
    H3Exact ↔ Ends (afterHit
      (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
      thirdA5Ge40ThinHit1015) :=
  official_high_after_direct_four_0959.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdA5Ge40ThinB_valid_1015)).trans all_iff_ends)

#print axioms thirdA5Ge40ThinB_valid_1015
#print axioms official_high_after_direct_four_a5_thinB_1015

end RectangularH3.Backwards107
