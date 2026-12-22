import FirstAxis9BelowSplit2113
import FirstAxis9BelowSplitRank2113
import Odd7ShortShiftCut2113
namespace RectangularH3.Backwards107
def firstAxis9BelowSplitHit2113 : Scope := fun a b c =>
  ∃ m : ℕ, 5≤m ∧ m≤12 ∧ a=9 ∧ b=2*m ∧ c=2*m+8

theorem valid_first_axis9_below_split2113 : Valid firstAxis9BelowSplitHit2113 := by
  rintro a b c _ ⟨m,hm,hm',rfl,rfl,rfl⟩
  change GridSpan 9 (2*m) (2*m+8) (expected 9 (2*m) (2*m+8))
  rw [expected_9_even_short_below2113 hm hm']
  exact EarlyTransport46.grid_9_even_short_below_split2113 hm hm'

abbrev scopeAfterFirstAxis9BelowSplit2113 := afterHit scopeAfterOdd7ShortShift2113 firstAxis9BelowSplitHit2113

theorem official_after_first_axis9_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis9BelowSplit2113 :=
  official_after_odd7_short_shift2113.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis9_below_split2113)).trans all_iff_ends)

#print axioms valid_first_axis9_below_split2113
#print axioms official_after_first_axis9_below_split2113
#check official_after_first_axis9_below_split2113
end RectangularH3.Backwards107
