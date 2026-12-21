import OfficialAfterA17FourthAndCase3aD91031
import A17FifthLive1031
import ThirdWingThinA17Part04

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17FifthD9Hit1031 : Scope := fun a b c =>
  a = 17 ∧ (b = 55 ∨ b = 56 ∨ b = 57) ∧ c = a+b+1

theorem valid_third_wing_a17_fifth_d9_1031 : Valid thirdWingA17FifthD9Hit1031 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b; exact wing_thin_17_55_actual
  · subst b; exact wing_thin_17_56_actual
  · subst b; exact wing_thin_17_57_actual

abbrev scopeAfterThirdWingA17FifthD91031 :=
  afterHit scopeAfterCase3aD9A17Fourth1031 thirdWingA17FifthD9Hit1031

theorem official_after_third_wing_a17_fifth_d9_1031 :
    H3Exact ↔ Ends scopeAfterThirdWingA17FifthD91031 :=
  official_after_a17_fourth_and_case3a_d9_1031.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_a17_fifth_d9_1031)).trans all_iff_ends)

private theorem a17_fifth_live_d9_transfer_1031 {b c : ℕ}
    (h : scopeAfterThirdWingA17Fourth1015 17 b c ∧
      Cap scopeAfterThirdWingA17Fourth1015 17 b c) :
    scopeAfterCase3aD9A17Fourth1031 17 b c ∧
      Cap scopeAfterCase3aD9A17Fourth1031 17 b c :=
  ⟨⟨h.1, h.2, fun h9 => (by decide : (17 : ℕ) ≠ 13) h9.1⟩,
    fun hu hn => h.2 hu hn.1⟩

theorem a17_fifth_live_after_d9_1031 :
    (scopeAfterCase3aD9A17Fourth1031 17 55 73 ∧ Cap scopeAfterCase3aD9A17Fourth1031 17 55 73) ∧
    (scopeAfterCase3aD9A17Fourth1031 17 56 74 ∧ Cap scopeAfterCase3aD9A17Fourth1031 17 56 74) ∧
    (scopeAfterCase3aD9A17Fourth1031 17 57 75 ∧ Cap scopeAfterCase3aD9A17Fourth1031 17 57 75) :=
  ⟨a17_fifth_live_d9_transfer_1031 wing_17_55_live1031,
    a17_fifth_live_d9_transfer_1031 wing_17_56_live1031,
    a17_fifth_live_d9_transfer_1031 wing_17_57_live1031⟩

#print axioms a17_fifth_live_after_d9_1031
#print axioms valid_third_wing_a17_fifth_d9_1031
#print axioms official_after_third_wing_a17_fifth_d9_1031
end RectangularH3.Backwards107
