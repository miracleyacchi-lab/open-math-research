import OddT2Actual6713AfterBelowThreeCut2333
import Band91LiveP192253
namespace RectangularH3.Backwards107
theorem band91_live_p21_2333 : Strict 13 13 91 ∧
  scopeAfterOddT2Residual67132253 13 13 91 ∧ Cap scopeAfterOddT2Residual67132253 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p19_2253
  have hn : ¬belowThree15Hit2333 13 13 91 := by
    rintro ⟨m,_,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  have h20 : scopeAfterBelowThree15_2333 13 13 91 := ⟨hp,hc,hn⟩
  have hn2 : ¬oddT2Residual6713Hit2253 13 13 91 := by
    rintro ⟨ha,_,_⟩
    omega
  exact ⟨hs,⟨h20,hcap _,hn2⟩,hcap _⟩
#print axioms band91_live_p21_2333
end RectangularH3.Backwards107
