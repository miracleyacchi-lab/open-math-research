import Odd5ShortShift2253
import Odd5ShortRank2253
import FirstAxis5913P16Compact2253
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

theorem odd5_short_shift_nonempty2253 :
    Strict 5 9 13 ∧ scopeAfterBelowTwoSymbolic2253 5 9 13 ∧
      Cap scopeAfterBelowTwoSymbolic2253 5 9 13 ∧ ¬scopeAfterOdd5ShortShift2253 5 9 13 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_5913_p16_live2253
  have hn : ¬fourShortShiftHit2253 5 9 13 := by
    unfold fourShortShiftHit2253
    decide
  have h17 : scopeAfterFourShortShift2253 5 9 13 := ⟨hp,hc,hn⟩
  have hc17 : Cap scopeAfterFourShortShift2253 5 9 13 := fun hu hs' => hc hu hs'.1
  have hn18 : ¬belowTwoSymbolicHit2253 5 9 13 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  have h18 : scopeAfterBelowTwoSymbolic2253 5 9 13 := ⟨h17,hc17,hn18⟩
  have hc18 : Cap scopeAfterBelowTwoSymbolic2253 5 9 13 := fun hu hs' => hc17 hu hs'.1
  exact ⟨hs,h18,hc18,fun h => h.2.2 ⟨4,by decide,rfl,rfl,rfl⟩⟩

#print axioms valid_odd5_short_shift2253
#print axioms official_after_odd5_short_shift2253
#print axioms odd5_short_shift_nonempty2253
end RectangularH3.Backwards107
