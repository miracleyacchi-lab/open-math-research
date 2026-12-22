import GeneralEvenShortShift2033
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

#print axioms valid_even_short_shift2033
#print axioms official_after_even_short_shift2033
#check official_after_even_short_shift2033
end RectangularH3.Backwards107
