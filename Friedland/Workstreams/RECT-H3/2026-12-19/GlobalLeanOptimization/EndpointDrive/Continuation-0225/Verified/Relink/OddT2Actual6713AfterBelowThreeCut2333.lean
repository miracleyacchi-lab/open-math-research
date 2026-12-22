import OddT2Actual67132253
import BelowThree15Cut2333

namespace RectangularH3.Backwards107

def oddT2Residual6713Hit2253 : Scope := fun a b c => a=6 ∧ b=7 ∧ c=13

theorem valid_odd_t2_residual_6713_2253 : Valid oddT2Residual6713Hit2253 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 6 7 13 (expected 6 7 13)
  rw [show expected 6 7 13=23 by decide +kernel]
  exact EarlyTransport46.OddT2Actual67132253.grid_6_7_13_2253

abbrev scopeAfterOddT2Residual67132253 := afterHit scopeAfterBelowThree15_2333 oddT2Residual6713Hit2253

theorem official_after_odd_t2_residual_6713_2253 :
    H3Exact ↔ Ends scopeAfterOddT2Residual67132253 :=
  official_after_below_three15_2333.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_t2_residual_6713_2253)).trans all_iff_ends)

#print axioms valid_odd_t2_residual_6713_2253
#print axioms official_after_odd_t2_residual_6713_2253
#check official_after_odd_t2_residual_6713_2253
end RectangularH3.Backwards107
