import OddSevenT4AfterOddT2ResidualCut2333
import Band91LiveP212333
namespace RectangularH3.Backwards107
theorem band91_live_p22_0013 : Strict 13 13 91 ∧
  scopeAfterOddSevenT42333 13 13 91 ∧ Cap scopeAfterOddSevenT42333 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p21_2333
  have hn : ¬oddSevenT4Hit2333 13 13 91 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,hcap _⟩
#print axioms band91_live_p22_0013
end RectangularH3.Backwards107
