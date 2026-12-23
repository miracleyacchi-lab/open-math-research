import Five1014CutP360812
import P36Five1216Actual0853
namespace RectangularH3.Backwards107
theorem five_12_16_p37_actual0853 :
    Strict 5 12 16 ∧ expected 5 12 16=31 ∧
      16=smallRankHigh0225 5 12 31 ∧ scopeAfterFive10140812 5 12 16 ∧
      Cap scopeAfterFive10140812 5 12 16 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p36_actual0853
  have hn : ¬five1014Hit0812 5 12 16 := by unfold five1014Hit0812; omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_16_p37_actual0853
end RectangularH3.Backwards107
