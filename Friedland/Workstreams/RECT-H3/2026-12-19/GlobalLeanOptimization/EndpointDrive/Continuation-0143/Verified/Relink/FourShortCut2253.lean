import Even4ShortActive2253
import Odd4ShortActive2253
import OddFourShortShiftCut2159

namespace RectangularH3.Backwards107

def fourShortShiftHit2253 : Scope := fun a b c =>
  a=4 ∧ 8≤b ∧ c=b+3

theorem valid_four_short_shift2253 : Valid fourShortShiftHit2253 := by
  rintro a b c _ ⟨rfl,hb,rfl⟩
  let m := b/2
  have hm : 4≤m := by dsimp [m]; omega
  have hs : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
  change GridSpan 4 b (b+3) (expected 4 b (b+3))
  rcases hs with hs|hs
  · rw [hs,expected_even_four_short2253 hm]
    exact EarlyTransport46.grid_even_four_short2253 hm
  · rw [hs]
    change GridSpan 4 (2*m+1) (2*m+4) (expected 4 (2*m+1) (2*m+4))
    rw [expected_odd_four_short_axis2253 hm]
    exact EarlyTransport46.grid_odd_four_short_axis2253 hm

abbrev scopeAfterFourShortShift2253 := afterHit scopeAfterOddFourShortShift2159 fourShortShiftHit2253

theorem official_after_four_short_shift2253 : H3Exact ↔ Ends scopeAfterFourShortShift2253 :=
  official_after_odd_four_short_shift2159.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_four_short_shift2253)).trans all_iff_ends)

#print axioms valid_four_short_shift2253
#print axioms official_after_four_short_shift2253
#check official_after_four_short_shift2253
end RectangularH3.Backwards107
