import Odd5ShortShift2253
import Odd5ShortRank2253
import BelowTwoCut2253

namespace RectangularH3.Backwards107

def odd5ShortShiftHit2253 : Scope := fun a b c =>
  ∃ m : ℕ, 4≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+5

theorem valid_odd5_short_shift2253 : Valid odd5ShortShiftHit2253 := by
  rintro a b c _ ⟨m,hm,rfl,rfl,rfl⟩
  change GridSpan 5 (2*m+1) (2*m+5) (expected 5 (2*m+1) (2*m+5))
  rw [expected_odd_five_short2253 hm]
  exact EarlyTransport46.grid_5_odd_short_shift2253 hm

abbrev scopeAfterOdd5ShortShift2253 := afterHit scopeAfterBelowTwoSymbolic2253 odd5ShortShiftHit2253

theorem official_after_odd5_short_shift2253 : H3Exact ↔ Ends scopeAfterOdd5ShortShift2253 :=
  official_after_below_two_symbolic2253.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd5_short_shift2253)).trans all_iff_ends)

#print axioms valid_odd5_short_shift2253
#print axioms official_after_odd5_short_shift2253
#check official_after_odd5_short_shift2253
end RectangularH3.Backwards107
