import Five1014CutP360812
import P36Five812Actual0853
namespace RectangularH3.Backwards107
theorem five_8_12_p37_actual0853 :
    Strict 5 8 12 ∧ expected 5 8 12=21 ∧
      12=smallRankHigh0225 5 8 21 ∧ scopeAfterFive10140812 5 8 12 ∧
      Cap scopeAfterFive10140812 5 8 12 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_8_12_p36_actual0853
  have hn : ¬five1014Hit0812 5 8 12 := by unfold five1014Hit0812; omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_8_12_p37_actual0853
end RectangularH3.Backwards107
