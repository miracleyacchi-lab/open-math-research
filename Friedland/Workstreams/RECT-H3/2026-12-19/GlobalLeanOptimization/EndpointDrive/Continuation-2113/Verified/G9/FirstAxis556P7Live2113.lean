import GeneralEvenShortShiftCut2033
import FirstAxis556P5Live2033

namespace RectangularH3.Backwards107

theorem first_axis_556_p7_live2113 :
    Strict 5 5 6 ∧ scopeAfterEvenShortShift2033 5 5 6 ∧
      Cap scopeAfterEvenShortShift2033 5 5 6 := by
  obtain ⟨hs,h5,hc⟩ := first_axis_556_p5_live2033
  have h6 : scopeAfterFirstAxis7ShortShift2033 5 5 6 := by
    refine ⟨h5,hc,?_⟩
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  have hcap (P : Scope) : Cap P 5 5 6 := fun _ _ => by decide +kernel
  have h7 : scopeAfterEvenShortShift2033 5 5 6 := by
    refine ⟨h6,hcap _,?_⟩
    rintro ⟨m,ha,hm,hb,hc,hr⟩
    omega
  exact ⟨hs,h7,hcap _⟩

#print axioms first_axis_556_p7_live2113
end RectangularH3.Backwards107
