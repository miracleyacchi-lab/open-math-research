import OfficialAfterBalancedD8Paper2232

namespace RectangularH3.Backwards107

/-- The actual conditions of the accepted odd two-normal construction.
The older high-width Case3a guard is not a geometric hypothesis here. -/
def oddSecondActualHit2258 (a b c : Nat) : Prop :=
  5 ≤ a ∧ deficit a b c = L a b + 2 ∧
  (a+b)%2 = 1 ∧ 9 ≤ (a+b)/2 ∧ (a+b)/2+2 ≤ b

theorem valid_odd_second_actual_2258 : Valid oddSecondActualHit2258 := by
  rintro a b c hs ⟨ha,hE,ho,hm,hb⟩
  exact Four.odd_shared_large_grid_1000 hs ha hE (by omega) hm hb

abbrev scopeAfterOddSecondActual2258 :=
  afterHit scopeAfterBalancedD8Paper2232 oddSecondActualHit2258

theorem official_after_odd_second_actual_2258 :
    H3Exact ↔ Ends scopeAfterOddSecondActual2258 :=
  official_after_balanced_d8_paper_2232.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_second_actual_2258)).trans all_iff_ends)

#print axioms valid_odd_second_actual_2258
#print axioms official_after_odd_second_actual_2258
end RectangularH3.Backwards107
