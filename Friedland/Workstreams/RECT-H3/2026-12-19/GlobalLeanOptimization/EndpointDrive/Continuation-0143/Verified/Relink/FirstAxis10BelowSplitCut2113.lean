import FirstAxis10BelowSplit2113
import FirstAxis10BelowSplitRank2113
import FirstAxis9BelowSplitCut2113
namespace RectangularH3.Backwards107
def firstAxis10BelowSplitHit2113 : Scope := fun a b c =>
  ∃ m : ℕ, 5≤m ∧ m≤7 ∧ a=10 ∧ b=2*m ∧ c=2*m+9

theorem valid_first_axis10_below_split2113 : Valid firstAxis10BelowSplitHit2113 := by
  rintro a b c _ ⟨m,hm,hm',rfl,rfl,rfl⟩
  change GridSpan 10 (2*m) (2*m+9) (expected 10 (2*m) (2*m+9))
  rw [expected_10_even_short_below2113 hm hm']
  exact EarlyTransport46.grid_10_even_short_below_split2113 hm hm'

abbrev scopeAfterFirstAxis10BelowSplit2113 := afterHit scopeAfterFirstAxis9BelowSplit2113 firstAxis10BelowSplitHit2113

theorem official_after_first_axis10_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis10BelowSplit2113 :=
  official_after_first_axis9_below_split2113.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis10_below_split2113)).trans all_iff_ends)

#print axioms valid_first_axis10_below_split2113
#print axioms official_after_first_axis10_below_split2113
#check official_after_first_axis10_below_split2113
end RectangularH3.Backwards107
