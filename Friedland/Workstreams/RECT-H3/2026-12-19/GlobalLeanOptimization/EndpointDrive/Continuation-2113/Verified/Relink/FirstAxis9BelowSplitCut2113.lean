import FirstAxis9BelowSplit2113
import FirstAxis9BelowSplitRank2113
import FirstAxis91018P8Live2113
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

theorem first_axis9_below_split_nonempty2113 :
    Strict 9 10 18 ∧ scopeAfterOdd7ShortShift2113 9 10 18 ∧
      Cap scopeAfterOdd7ShortShift2113 9 10 18 ∧ ¬scopeAfterFirstAxis9BelowSplit2113 9 10 18 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_91018_p8_live2113
  have hn0 : ¬firstAxis556Hit2113 9 10 18 := by unfold firstAxis556Hit2113; decide +kernel
  have hn1 : ¬odd7ShortShiftHit2113 9 10 18 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 9 10 18 := fun _ _ => by decide +kernel
  have hP9 : scopeAfterFirstAxis5562113 9 10 18 := ⟨hp,hc,hn0⟩
  have hP10 : scopeAfterOdd7ShortShift2113 9 10 18 := ⟨hP9,hcap _,hn1⟩
  exact ⟨hs,hP10,hcap _,fun h => h.2.2 ⟨5,by decide,by decide,rfl,rfl,rfl⟩⟩
#print axioms valid_first_axis9_below_split2113
#print axioms official_after_first_axis9_below_split2113
#print axioms first_axis9_below_split_nonempty2113
end RectangularH3.Backwards107
