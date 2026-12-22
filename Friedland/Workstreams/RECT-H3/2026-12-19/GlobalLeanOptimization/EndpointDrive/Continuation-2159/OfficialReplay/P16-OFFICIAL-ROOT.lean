import OddFourBlockGrid2159
import OddFourBlockRank2159
import OddFour164560LiveP152159

namespace RectangularH3.Backwards107

def oddFourShortShiftHit2159 : Scope := fun a b c =>
  ∃ h m : ℕ, 2≤h ∧ h+1≤m ∧ (h-1)*(8*h-1)<4*m+2*h ∧
    a=h*4 ∧ b=2*m+1 ∧ c=2*m+h*4

theorem valid_odd_four_short_shift2159 : Valid oddFourShortShiftHit2159 := by
  rintro a b c _ ⟨h,m,hh,hm,hr,rfl,rfl,rfl⟩
  change GridSpan (h*4) (2*m+1) (2*m+h*4) (expected (h*4) (2*m+1) (2*m+h*4))
  rw [(odd_four_rank_gate2159 hh).mpr hr]
  exact EarlyTransport46.OddFourBlock2159.grid_odd_four_blocks2159 hh hm

abbrev scopeAfterOddFourShortShift2159 := afterHit scopeAfterOddShortTail2159 oddFourShortShiftHit2159

theorem official_after_odd_four_short_shift2159 : H3Exact ↔ Ends scopeAfterOddFourShortShift2159 :=
  official_after_odd_short_tail2159.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_four_short_shift2159)).trans all_iff_ends)

theorem odd_four_short_shift_nonempty2159 :
    Strict 16 45 60 ∧ scopeAfterOddShortTail2159 16 45 60 ∧
      Cap scopeAfterOddShortTail2159 16 45 60 ∧ ¬scopeAfterOddFourShortShift2159 16 45 60 := by
  obtain ⟨hs,hp,hc⟩ := odd_four_164560_live_p15_2159
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨4,22,by decide,by decide,by decide,rfl,rfl,rfl⟩⟩

#print axioms valid_odd_four_short_shift2159
#print axioms official_after_odd_four_short_shift2159
#print axioms odd_four_short_shift_nonempty2159
end RectangularH3.Backwards107
