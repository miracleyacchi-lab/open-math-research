import FirstAxis81017P4Live2033
import FirstAxis7ShortShiftCut2033
namespace RectangularH3.Backwards107
theorem first_axis_81017_p6_live2033 : Strict 8 10 17 ∧
    scopeAfterFirstAxis7ShortShift2033 8 10 17 ∧ Cap scopeAfterFirstAxis7ShortShift2033 8 10 17 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_81017_p4_live1949
  have hn : ¬ firstAxis469Hit2033 8 10 17 := by unfold firstAxis469Hit2033; decide +kernel
  have hcap (P : Scope) : Cap P 8 10 17 := fun _ _ => by decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 8 10 17 := ⟨hp,hc,hn⟩
  have hn7 : ¬ firstAxis7ShortShiftHit2033 8 10 17 := by
    rintro ⟨m,_,hh,_,_⟩
    omega
  exact ⟨hs,⟨hp5,hcap _,hn7⟩,hcap _⟩
#print axioms first_axis_81017_p6_live2033
end RectangularH3.Backwards107
