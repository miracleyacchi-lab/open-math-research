import GeneralEvenShortShift2033
import FirstAxis81017P6Live2033
import FirstAxis7ShortShiftCut2033

namespace RectangularH3.Backwards107
def evenShortShiftHit2033 : Scope := fun a b c =>
  ∃ m : ℕ, 7≤a ∧ 5≤m ∧ b=2*m ∧ c=2*m+a-1 ∧
    expected a b c=a*m+(a+3)/4

theorem valid_even_short_shift2033 : Valid evenShortShiftHit2033 := by
  rintro a b c _ ⟨m,ha,hm,rfl,rfl,hr⟩
  change GridSpan _ _ _ (expected _ _ _)
  rw [hr]
  exact EarlyTransport46.grid_even_short_shift2033 ha hm

abbrev scopeAfterEvenShortShift2033 :=
  afterHit scopeAfterFirstAxis7ShortShift2033 evenShortShiftHit2033

theorem official_after_even_short_shift2033 :
    H3Exact ↔ Ends scopeAfterEvenShortShift2033 :=
  official_after_first_axis7_short_shift2033.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_short_shift2033)).trans all_iff_ends)

theorem even_short_shift_nonempty2033 :
    Strict 8 10 17 ∧ scopeAfterFirstAxis7ShortShift2033 8 10 17 ∧
      Cap scopeAfterFirstAxis7ShortShift2033 8 10 17 ∧ ¬scopeAfterEvenShortShift2033 8 10 17 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_81017_p6_live2033
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨5,by decide +kernel,by decide +kernel,rfl,rfl,by decide +kernel⟩⟩
#print axioms valid_even_short_shift2033
#print axioms official_after_even_short_shift2033
#print axioms even_short_shift_nonempty2033
end RectangularH3.Backwards107
