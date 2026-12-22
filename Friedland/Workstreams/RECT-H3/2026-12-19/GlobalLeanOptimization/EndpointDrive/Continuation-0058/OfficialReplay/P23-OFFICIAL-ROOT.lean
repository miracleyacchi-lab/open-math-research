import OddSevenT4AfterOddT2ResidualCut2333
import FirstAxis557P220058
import FirstAxis557Grid2333

namespace RectangularH3.Backwards107

def firstAxis557Hit0058 : Scope := fun a b c => a=5 ∧ b=5 ∧ c=7

theorem valid_first_axis_557_0058 : Valid firstAxis557Hit0058 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 5 7 (expected 5 5 7)
  rw [show expected 5 5 7=12 by decide +kernel]
  exact FirstAxis557.grid_5_5_7_2333

abbrev scopeAfterFirstAxis5570058 := afterHit scopeAfterOddSevenT42333 firstAxis557Hit0058

theorem official_after_first_axis_557_0058 : H3Exact ↔ Ends scopeAfterFirstAxis5570058 :=
  official_after_odd_seven_t4_2333.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis_557_0058)).trans all_iff_ends)

theorem first_axis_557_nonempty0058 :
    Strict 5 5 7 ∧ scopeAfterOddSevenT42333 5 5 7 ∧ Cap scopeAfterOddSevenT42333 5 5 7 ∧
      ¬scopeAfterFirstAxis5570058 5 5 7 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_557_p22_live0013
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨rfl,rfl,rfl⟩⟩

#print axioms valid_first_axis_557_0058
#print axioms official_after_first_axis_557_0058
#print axioms first_axis_557_nonempty0058
end RectangularH3.Backwards107
