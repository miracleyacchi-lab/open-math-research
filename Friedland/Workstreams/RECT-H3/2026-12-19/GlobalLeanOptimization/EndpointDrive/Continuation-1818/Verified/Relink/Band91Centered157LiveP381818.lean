import OfficialD242772AfterP370203
import Band91ScopeP37Candidate1702
import Centered157OriginalP37Live1419

namespace RectangularH3.Backwards107

/-- The actual earlier live point is distinct from the new D2 singleton.
The *new* Cap follows from the actual next-width rank jump, not from weakening
the old Scope or treating its Cap as monotone in the scope contravariantly. -/
theorem band91_live_actual_p38_1818 :
    Strict 13 13 91 ∧ scopeAfterG29D2Both0203 13 13 91 ∧ Cap scopeAfterG29D2Both0203 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_original_p37_live_1702
  have hnot : ¬ fixedD242772Hit0203 13 13 91 := by unfold fixedD242772Hit0203; decide +kernel
  exact ⟨hs,⟨hp,hc,hnot⟩,fun _ _ => by decide +kernel⟩

theorem centered157_live_actual_p38_1818 :
    Strict 25 76 157 ∧ scopeAfterG29D2Both0203 25 76 157 ∧ Cap scopeAfterG29D2Both0203 25 76 157 := by
  obtain ⟨hs,hp,hc⟩ := centered157_original_p37_live1419
  have hnot : ¬ fixedD242772Hit0203 25 76 157 := by unfold fixedD242772Hit0203; decide +kernel
  exact ⟨hs,⟨hp,hc,hnot⟩,fun _ _ => by decide +kernel⟩

#print axioms band91_live_actual_p38_1818
#print axioms centered157_live_actual_p38_1818
end RectangularH3.Backwards107
