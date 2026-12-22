import FirstAxis74047P4Live2113
import GeneralEvenShortShiftCut2033
namespace RectangularH3.Backwards107
theorem first_axis_74047_p7_live2113 : Strict 7 40 47 ∧
    scopeAfterEvenShortShift2033 7 40 47 ∧ Cap scopeAfterEvenShortShift2033 7 40 47 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_74047_p4_live1949
  have hn : ¬ firstAxis469Hit2033 7 40 47 := by unfold firstAxis469Hit2033; decide +kernel
  have hcap (P : Scope) : Cap P 7 40 47 := fun _ _ => by decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 7 40 47 := ⟨hp,hc,hn⟩
  have hn7 : ¬ firstAxis7ShortShiftHit2033 7 40 47 := by
    rintro ⟨m,_,_,hb,hc⟩
    omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 7 40 47 := ⟨hp5,hcap _,hn7⟩
  have hn8 : ¬ evenShortShiftHit2033 7 40 47 := by
    rintro ⟨m,_,_,hb,hc,_⟩
    omega
  exact ⟨hs,⟨hp6,hcap _,hn8⟩,hcap _⟩
#print axioms first_axis_74047_p7_live2113
end RectangularH3.Backwards107
