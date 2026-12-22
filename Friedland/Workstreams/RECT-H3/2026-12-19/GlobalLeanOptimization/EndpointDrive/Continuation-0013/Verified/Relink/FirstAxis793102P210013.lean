import FirstAxis793102P190013
import OddT2Actual6713AfterBelowThreeCut2333

namespace RectangularH3.Backwards107

theorem first_axis_793102_p21_live0013 :
    Strict 7 93 102 ∧ scopeAfterOddT2Residual67132253 7 93 102 ∧
      Cap scopeAfterOddT2Residual67132253 7 93 102 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_793102_p19_live2333
  have hn20 : ¬belowThree15Hit2333 7 93 102 := by
    rintro ⟨m,hm,hM,ha,hb,hc⟩
    omega
  have h20 : scopeAfterBelowThree15_2333 7 93 102 := ⟨hp,hc,hn20⟩
  have hc20 : Cap scopeAfterBelowThree15_2333 7 93 102 := fun hu hi => hc hu hi.1
  have hn21 : ¬oddT2Residual6713Hit2253 7 93 102 := by
    unfold oddT2Residual6713Hit2253
    decide
  have h21 : scopeAfterOddT2Residual67132253 7 93 102 := ⟨h20,hc20,hn21⟩
  have hc21 : Cap scopeAfterOddT2Residual67132253 7 93 102 := fun hu hi => hc20 hu hi.1
  exact ⟨hs,h21,hc21⟩

#print axioms first_axis_793102_p21_live0013
end RectangularH3.Backwards107
