import GeneralEvenT2FullShift2113
import FirstAxis74047P7Live2113
import GeneralEvenShortShiftCut2033
namespace RectangularH3.Backwards107

def evenT2ShiftHit2113 : Scope := fun a b c =>
  ∃ m : ℕ, 7≤a ∧ 7≤m ∧ b=2*m ∧ c=2*m+a ∧
    expected a b c=a*m+(a+1)/2

theorem valid_even_t2_shift2113 : Valid evenT2ShiftHit2113 := by
  rintro a b c _ ⟨m,ha,hm,rfl,rfl,hr⟩
  change GridSpan _ _ _ (expected _ _ _)
  rw [hr]
  exact EarlyTransport46.grid_even_t2_full_shift2113 ha hm

abbrev scopeAfterEvenT2Shift2113 := afterHit scopeAfterEvenShortShift2033 evenT2ShiftHit2113

theorem official_after_even_t2_shift2113 :
    H3Exact ↔ Ends scopeAfterEvenT2Shift2113 :=
  official_after_even_short_shift2033.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_t2_shift2113)).trans all_iff_ends)

theorem even_t2_shift_nonempty2113 :
    Strict 7 40 47 ∧ scopeAfterEvenShortShift2033 7 40 47 ∧
      Cap scopeAfterEvenShortShift2033 7 40 47 ∧ ¬scopeAfterEvenT2Shift2113 7 40 47 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_74047_p7_live2113
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨20,by decide +kernel,by decide +kernel,rfl,rfl,by decide +kernel⟩⟩
#print axioms valid_even_t2_shift2113
#print axioms official_after_even_t2_shift2113
#print axioms even_t2_shift_nonempty2113
end RectangularH3.Backwards107
