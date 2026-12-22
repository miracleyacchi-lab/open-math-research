import FirstAxis469Cut2033
import Band91LiveAfter4471949
namespace RectangularH3.Backwards107
theorem band91_live_after_first_axis_4692033 :
    Strict 13 13 91 ∧ scopeAfterFirstAxis4692033 13 13 91 ∧
      Cap scopeAfterFirstAxis4692033 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_first_axis_4471949
  exact ⟨hs,⟨hp,hc,by unfold firstAxis469Hit2033; decide +kernel⟩,
    fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_after_first_axis_4692033
end RectangularH3.Backwards107
