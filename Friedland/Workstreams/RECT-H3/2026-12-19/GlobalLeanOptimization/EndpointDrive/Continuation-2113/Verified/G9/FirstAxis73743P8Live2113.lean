import FirstAxis73743P4Live2113
import GeneralEvenT2Cut2113
namespace RectangularH3.Backwards107
theorem first_axis_73743_p8_live2113 : Strict 7 37 43 ∧
    scopeAfterEvenT2Shift2113 7 37 43 ∧ Cap scopeAfterEvenT2Shift2113 7 37 43 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_73743_p4_live1949
  have hn : ¬ firstAxis469Hit2033 7 37 43 := by unfold firstAxis469Hit2033; decide +kernel
  have hcap (P : Scope) : Cap P 7 37 43 := fun _ _ => by decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 7 37 43 := ⟨hp,hc,hn⟩
  have hn7 : ¬ firstAxis7ShortShiftHit2033 7 37 43 := by
    rintro ⟨m,_,_,hb,_⟩
    omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 7 37 43 := ⟨hp5,hcap _,hn7⟩
  have hn8 : ¬ evenShortShiftHit2033 7 37 43 := by
    rintro ⟨m,_,_,hb,_,_⟩
    omega
  have hp7 : scopeAfterEvenShortShift2033 7 37 43 := ⟨hp6,hcap _,hn8⟩
  have hn9 : ¬ evenT2ShiftHit2113 7 37 43 := by
    rintro ⟨m,_,_,hb,_,_⟩
    omega
  exact ⟨hs,⟨hp7,hcap _,hn9⟩,hcap _⟩
#print axioms first_axis_73743_p8_live2113
end RectangularH3.Backwards107
