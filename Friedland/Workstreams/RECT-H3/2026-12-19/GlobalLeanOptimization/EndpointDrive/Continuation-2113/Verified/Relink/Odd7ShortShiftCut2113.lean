import Odd7ShortShift2113
import Odd7ShortRank2113
import FirstAxis73743P8Live2113
import FirstAxis556Cut2113
namespace RectangularH3.Backwards107
def odd7ShortShiftHit2113 : Scope := fun a b c =>
  ∃ m : ℕ, 17≤m ∧ a=7 ∧ b=2*m+1 ∧ c=2*m+7

theorem valid_odd7_short_shift2113 : Valid odd7ShortShiftHit2113 := by
  rintro a b c _ ⟨m,hm,rfl,rfl,rfl⟩
  change GridSpan 7 (2*m+1) (2*m+7) (expected 7 (2*m+1) (2*m+7))
  rw [expected_7_odd_short_shift2113 hm]
  exact EarlyTransport46.grid_7_odd_short_shift2113 (by omega)

abbrev scopeAfterOdd7ShortShift2113 := afterHit scopeAfterFirstAxis5562113 odd7ShortShiftHit2113

theorem official_after_odd7_short_shift2113 : H3Exact ↔ Ends scopeAfterOdd7ShortShift2113 :=
  official_after_first_axis_556_2113.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd7_short_shift2113)).trans all_iff_ends)

theorem odd7_short_shift_nonempty2113 :
    Strict 7 37 43 ∧ scopeAfterFirstAxis5562113 7 37 43 ∧
      Cap scopeAfterFirstAxis5562113 7 37 43 ∧ ¬scopeAfterOdd7ShortShift2113 7 37 43 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_73743_p8_live2113
  have hno : ¬firstAxis556Hit2113 7 37 43 := by unfold firstAxis556Hit2113; decide +kernel
  have hcap (P : Scope) : Cap P 7 37 43 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hno⟩,hcap _,fun h => h.2.2 ⟨18,by decide,rfl,rfl,rfl⟩⟩
#print axioms valid_odd7_short_shift2113
#print axioms official_after_odd7_short_shift2113
#print axioms odd7_short_shift_nonempty2113
end RectangularH3.Backwards107
