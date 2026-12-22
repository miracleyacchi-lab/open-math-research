import FirstAxis557Cut0058
import FirstAxis51822P220058
namespace RectangularH3.Backwards107

theorem first_axis_51822_p23_live0058 :
    Strict 5 18 22 ∧ scopeAfterFirstAxis5570058 5 18 22 ∧ Cap scopeAfterFirstAxis5570058 5 18 22 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_51822_p22_live0013
  have hh : ¬firstAxis557Hit0058 5 18 22 := by
    unfold firstAxis557Hit0058
    decide
  exact ⟨hs,⟨hp,hc,hh⟩,fun hu hn => hc hu hn.1⟩

#print axioms first_axis_51822_p23_live0058
end RectangularH3.Backwards107
