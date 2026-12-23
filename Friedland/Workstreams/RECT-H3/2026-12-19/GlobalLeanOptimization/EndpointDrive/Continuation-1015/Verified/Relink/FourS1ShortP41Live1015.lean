import FiveS1CutP401015
import FourS1ShortLiveP401015

namespace RectangularH3.Backwards107
theorem four_6_13_p41_live1015 :
    Strict 4 6 13 ∧ scopeAfterFiveFirstExcess1015 4 6 13 ∧
      Cap scopeAfterFiveFirstExcess1015 4 6 13 ∧
      expected 4 6 13=15 ∧ deficit 4 6 13=L 4 6+1 := by
  obtain ⟨hs,h40,hcap,hr,he⟩ := four_6_13_p40_live1015
  have hn : ¬fiveFirstExcessHit1015 4 6 13 := by unfold fiveFirstExcessHit1015; omega
  have h41 : scopeAfterFiveFirstExcess1015 4 6 13 := ⟨h40,hcap,hn⟩
  have hcap41 : Cap scopeAfterFiveFirstExcess1015 4 6 13 := fun hu hp=>hcap hu hp.1
  exact ⟨hs,h41,hcap41,hr,he⟩
#print axioms four_6_13_p41_live1015
end RectangularH3.Backwards107
