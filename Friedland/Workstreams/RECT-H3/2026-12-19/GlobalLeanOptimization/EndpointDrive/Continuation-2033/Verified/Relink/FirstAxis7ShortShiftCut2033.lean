import FirstAxis7EvenShortShift2033
import FirstAxis7EvenShortRank2033
import FirstAxis71622P5Live2033
import FirstAxis469Cut2033

namespace RectangularH3.Backwards107

def firstAxis7ShortShiftHit2033 : Scope := fun a b c =>
  ∃ m : ℕ, 5 ≤ m ∧ a=7 ∧ b=2*m ∧ c=2*m+6

theorem valid_first_axis7_short_shift2033 : Valid firstAxis7ShortShiftHit2033 := by
  rintro a b c _ ⟨m,hm,rfl,rfl,rfl⟩
  change GridSpan 7 (2*m) (2*m+6) (expected 7 (2*m) (2*m+6))
  rw [expected_7_even_short_shift2033 hm]
  exact EarlyTransport46.grid_7_even_short_shift2033 hm

abbrev scopeAfterFirstAxis7ShortShift2033 :=
  afterHit scopeAfterFirstAxis4692033 firstAxis7ShortShiftHit2033

theorem official_after_first_axis7_short_shift2033 :
    H3Exact ↔ Ends scopeAfterFirstAxis7ShortShift2033 :=
  official_after_first_axis_469_2033.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis7_short_shift2033)).trans all_iff_ends)

theorem first_axis7_short_shift_nonempty2033 :
    Strict 7 16 22 ∧ scopeAfterFirstAxis4692033 7 16 22 ∧
      Cap scopeAfterFirstAxis4692033 7 16 22 ∧ ¬scopeAfterFirstAxis7ShortShift2033 7 16 22 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_71622_p5_live2033
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨8,by decide +kernel,rfl,rfl,rfl⟩⟩

#print axioms valid_first_axis7_short_shift2033
#print axioms official_after_first_axis7_short_shift2033
#print axioms first_axis7_short_shift_nonempty2033
end RectangularH3.Backwards107
