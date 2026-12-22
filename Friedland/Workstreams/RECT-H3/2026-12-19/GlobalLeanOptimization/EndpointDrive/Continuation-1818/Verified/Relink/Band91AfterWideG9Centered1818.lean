import OfficialAfterP38WideG9Centered1571818
import Band91Centered157SurviveWideG91818

namespace RectangularH3.Backwards107

theorem band91_live_after_centered157_1818 :
    Strict 13 13 91 ∧ scopeAfterP38WideG9Centered1571818 13 13 91 ∧
    Cap scopeAfterP38WideG9Centered1571818 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_p38_wide_g9_1818
  have hnot : ¬ centered157Hit1818 13 13 91 := by unfold centered157Hit1818; decide +kernel
  exact ⟨hs,⟨hp,hc,hnot⟩,fun _ _ => by decide +kernel⟩

#print axioms band91_live_after_centered157_1818
end RectangularH3.Backwards107
