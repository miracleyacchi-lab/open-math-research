import Odd6ShortShift2159
import Odd6ShortRank2159
import OfficialAfterBelowQSymbolic2159

namespace RectangularH3.Backwards107

def odd6ShortShiftHit2159 : Scope := fun a b c =>
  ∃ m : ℕ, 5≤m ∧ a=6 ∧ b=2*m+1 ∧ c=2*m+6

theorem valid_odd6_short_shift2159 : Valid odd6ShortShiftHit2159 := by
  rintro a b c _ ⟨m,hm,rfl,rfl,rfl⟩
  change GridSpan 6 (2*m+1) (2*m+6) (expected 6 (2*m+1) (2*m+6))
  rw [expected_6_odd_short_shift2159 hm]
  exact EarlyTransport46.grid_6_odd_short_shift2159 hm

abbrev scopeAfterOdd6ShortShift2159 := afterHit scopeAfterBelowQSymbolic2159 odd6ShortShiftHit2159

theorem official_after_odd6_short_shift2159 : H3Exact ↔ Ends scopeAfterOdd6ShortShift2159 :=
  official_after_below_q_symbolic2159.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd6_short_shift2159)).trans all_iff_ends)

#print axioms valid_odd6_short_shift2159
#print axioms official_after_odd6_short_shift2159
#check official_after_odd6_short_shift2159
end RectangularH3.Backwards107
