import OfficialHighAfterDirectFourA5ShortNe241104
import A5ActualWidthExceptional241104

namespace RectangularH3.Backwards107
open scoped Nat

/-- The exact a=5 component of the original AllFour disjunct, at every width. -/
def thirdA5RankFourHit1104 : Scope := fun a b c =>
  a=5 ∧ c=a+b+1 ∧ expected a b c=(a*(2*b+3))⌈/⌉4

theorem thirdA5RankFour_valid_1104 : Valid thirdA5RankFourHit1104 := by
  rintro a b c hs ⟨rfl,rfl,hfour⟩
  by_cases hbig : 29≤b
  · exact thirdA5Ge29Thin_valid_1031 hs ⟨rfl,rfl,hbig,hfour⟩
  by_cases h24 : b=24
  · subst b
    exact A5B24.grid_5_24_30_split_one_1104
  · exact thirdA5ShortNe24_valid_1104 hs ⟨rfl,rfl,by omega,h24,hfour⟩

/-- Actual high+DirectFour root with the complete original a=5 rank gate,
but no old AllFour a=4 or later A17/D2/D9/D7 cuts. -/
theorem official_high_after_direct_four_a5_rank_four_1104 :
    H3Exact ↔ Ends (afterHit
      (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
      thirdA5RankFourHit1104) :=
  official_high_after_direct_four_0959.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdA5RankFour_valid_1104)).trans all_iff_ends)

#print axioms thirdA5RankFour_valid_1104
#print axioms official_high_after_direct_four_a5_rank_four_1104
end RectangularH3.Backwards107
