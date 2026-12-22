import FirstAxis447CutPureRoster1858
import Band91AfterPureNumericRoster1858
namespace RectangularH3.Backwards107
theorem band91_live_after_first_axis_4471949 :
    Strict 13 13 91 ∧ scopeAfterFirstAxis4471858 13 13 91 ∧
      Cap scopeAfterFirstAxis4471858 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_pure_numeric_roster_1858
  exact ⟨hs,⟨hp,hc,by unfold firstAxis447Hit1858; decide +kernel⟩,
    fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_after_first_axis_4471949
end RectangularH3.Backwards107
