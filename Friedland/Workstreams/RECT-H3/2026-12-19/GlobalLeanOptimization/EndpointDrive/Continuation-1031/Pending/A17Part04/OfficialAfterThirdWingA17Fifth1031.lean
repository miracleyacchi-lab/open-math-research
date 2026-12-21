import A17FifthLive1031
import ThirdWingThinA17Part04

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17FifthHit1031 : Scope := fun a b c =>
  a = 17 ∧ (b = 55 ∨ b = 56 ∨ b = 57) ∧ c = a+b+1

theorem valid_third_wing_a17_fifth_1031 : Valid thirdWingA17FifthHit1031 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b; exact wing_thin_17_55_actual
  · subst b; exact wing_thin_17_56_actual
  · subst b; exact wing_thin_17_57_actual

abbrev scopeAfterThirdWingA17Fifth1031 :=
  afterHit scopeAfterThirdWingA17Fourth1015 thirdWingA17FifthHit1031

theorem official_after_third_wing_a17_fifth_1031 :
    H3Exact ↔ Ends scopeAfterThirdWingA17Fifth1031 :=
  official_after_third_wing_a17_fourth_1015.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_fifth_1031)).trans all_iff_ends)

#print axioms valid_third_wing_a17_fifth_1031
#print axioms official_after_third_wing_a17_fifth_1031
end RectangularH3.Backwards107
