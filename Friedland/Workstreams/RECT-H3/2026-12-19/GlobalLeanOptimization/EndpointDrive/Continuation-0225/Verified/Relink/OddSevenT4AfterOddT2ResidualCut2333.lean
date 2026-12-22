import OddSevenT4Active2253
import OddT2Actual6713AfterBelowThreeCut2333

namespace RectangularH3.Backwards107

def oddSevenT4Hit2333 : Scope := fun a b c =>
  ∃ m : ℕ, 46≤m ∧ a=7 ∧ b=2*m+1 ∧ c=2*m+10

theorem valid_odd_seven_t4_2333 : Valid oddSevenT4Hit2333 := by
  rintro a b c _ ⟨m,hm,rfl,rfl,rfl⟩
  change GridSpan 7 (2*m+1) (2*m+10) (expected 7 (2*m+1) (2*m+10))
  rw [expected_odd_seven_t4_2253 hm]
  exact EarlyTransport46.grid_odd_seven_t4_2253 hm

abbrev scopeAfterOddSevenT42333 := afterHit scopeAfterOddT2Residual67132253 oddSevenT4Hit2333

theorem official_after_odd_seven_t4_2333 : H3Exact ↔ Ends scopeAfterOddSevenT42333 :=
  official_after_odd_t2_residual_6713_2253.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_seven_t4_2333)).trans all_iff_ends)

#print axioms valid_odd_seven_t4_2333
#print axioms official_after_odd_seven_t4_2333
#check official_after_odd_seven_t4_2333
end RectangularH3.Backwards107
