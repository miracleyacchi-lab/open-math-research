import FirstAxis10BelowSplit2113
import FirstAxis10BelowSplitRank2113
import FirstAxis101019P8Live2113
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

theorem first_axis10_below_split_nonempty2113 :
    Strict 10 10 19 ∧ scopeAfterFirstAxis9BelowSplit2113 10 10 19 ∧
      Cap scopeAfterFirstAxis9BelowSplit2113 10 10 19 ∧ ¬scopeAfterFirstAxis10BelowSplit2113 10 10 19 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_101019_p8_live2113
  have hn0 : ¬firstAxis556Hit2113 10 10 19 := by unfold firstAxis556Hit2113; decide +kernel
  have hn1 : ¬odd7ShortShiftHit2113 10 10 19 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have hn2 : ¬firstAxis9BelowSplitHit2113 10 10 19 := by
    rintro ⟨m,_,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 10 10 19 := fun _ _ => by decide +kernel
  have hP9 : scopeAfterFirstAxis5562113 10 10 19 := ⟨hp,hc,hn0⟩
  have hP10 : scopeAfterOdd7ShortShift2113 10 10 19 := ⟨hP9,hcap _,hn1⟩
  have hP11 : scopeAfterFirstAxis9BelowSplit2113 10 10 19 := ⟨hP10,hcap _,hn2⟩
  exact ⟨hs,hP11,hcap _,fun h => h.2.2 ⟨5,by decide,by decide,rfl,rfl,rfl⟩⟩
#print axioms valid_first_axis10_below_split2113
#print axioms official_after_first_axis10_below_split2113
#print axioms first_axis10_below_split_nonempty2113
end RectangularH3.Backwards107
