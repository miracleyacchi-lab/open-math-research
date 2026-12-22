import FirstAxis71622P4Live2033
import FirstAxis469Cut2033
namespace RectangularH3.Backwards107
theorem first_axis_71622_p5_live2033 : Strict 7 16 22 ∧
    scopeAfterFirstAxis4692033 7 16 22 ∧ Cap scopeAfterFirstAxis4692033 7 16 22 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_71622_p4_live1949
  have hn : ¬ firstAxis469Hit2033 7 16 22 := by unfold firstAxis469Hit2033; decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,fun _ _ => by decide +kernel⟩
#print axioms first_axis_71622_p5_live2033
end RectangularH3.Backwards107
