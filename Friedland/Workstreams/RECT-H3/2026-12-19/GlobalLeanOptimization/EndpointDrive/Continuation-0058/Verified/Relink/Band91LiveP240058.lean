import EvenSmallShortCut0058
import Band91LiveP220013
namespace RectangularH3.Backwards107
theorem band91_live_p24_0058 : Strict 13 13 91 ∧
  scopeAfterEvenSmallShort0058 13 13 91 ∧ Cap scopeAfterEvenSmallShort0058 13 13 91 := by
  obtain ⟨hs,h22,hc22⟩ := band91_live_p22_0013
  have hn23 : ¬firstAxis557Hit0058 13 13 91 := by
    unfold firstAxis557Hit0058
    decide
  have h23 : scopeAfterFirstAxis5570058 13 13 91 := ⟨h22,hc22,hn23⟩
  have hc23 : Cap scopeAfterFirstAxis5570058 13 13 91 := fun hu hnext => hc22 hu hnext.1
  have hn24 : ¬evenSmallShortHit0058 13 13 91 := by
    rintro ⟨m,hb,h|h⟩ <;> have ha := h.1 <;> omega
  exact ⟨hs,⟨h23,hc23,hn24⟩,fun hu hnext => hc23 hu hnext.1⟩
#print axioms band91_live_p24_0058
end RectangularH3.Backwards107
