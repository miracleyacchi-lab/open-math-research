import FirstAxis61116P12Live2159
import OfficialAfterBelowQSymbolic2159
namespace RectangularH3.Backwards107

theorem first_axis_61116_p13_live2159 :
    Strict 6 11 16 ∧ scopeAfterBelowQSymbolic2159 6 11 16 ∧
      Cap scopeAfterBelowQSymbolic2159 6 11 16 := by
  obtain ⟨hs,h12,hc12⟩ := first_axis_61116_p12_live2159
  have hno : ¬belowQSymbolicHit2159 6 11 16 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms first_axis_61116_p13_live2159
end RectangularH3.Backwards107
