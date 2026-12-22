import FirstAxis41013P12Live2253
import OfficialAfterBelowQSymbolic2159
namespace RectangularH3.Backwards107

theorem first_axis_41013_p13_live2253 :
    Strict 4 10 13 ∧ scopeAfterBelowQSymbolic2159 4 10 13 ∧
      Cap scopeAfterBelowQSymbolic2159 4 10 13 := by
  obtain ⟨hs,h12,hc12⟩ := first_axis_41013_p12_live2253
  have hno : ¬belowQSymbolicHit2159 4 10 13 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms first_axis_41013_p13_live2253
end RectangularH3.Backwards107
