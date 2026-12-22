import GeneralEvenT2Cut2113
import FirstAxis556P7Live2113

namespace RectangularH3.Backwards107

theorem first_axis_556_p8_live2113 :
    Strict 5 5 6 ∧ scopeAfterEvenT2Shift2113 5 5 6 ∧
      Cap scopeAfterEvenT2Shift2113 5 5 6 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_556_p7_live2113
  have hn : ¬evenT2ShiftHit2113 5 5 6 := by
    rintro ⟨m,ha,hm,hb,hc,hr⟩
    omega
  have hcap (P : Scope) : Cap P 5 5 6 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,hcap _⟩
#print axioms first_axis_556_p8_live2113
end RectangularH3.Backwards107
