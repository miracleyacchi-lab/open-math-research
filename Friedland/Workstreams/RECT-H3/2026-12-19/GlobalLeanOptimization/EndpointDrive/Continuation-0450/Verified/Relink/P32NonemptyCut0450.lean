import Five1011P31Live0450
import EvenFiveCutP310450

namespace RectangularH3.Backwards107
theorem p32_even_five_new_rank_top_example0450 :
    Strict 5 10 11 ∧ expected 5 10 11=23 ∧ 11=smallRankHigh0225 5 10 23 ∧
      scopeAfterOddFiveBottom0411 5 10 11 ∧ Cap scopeAfterOddFiveBottom0411 5 10 11 ∧
      fiveBottomEvenHit0411 5 10 11 ∧ ¬scopeAfterEvenFiveBottom0450 5 10 11 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_11_p31_live0450
  have hg : fiveBottomEvenHit0411 5 10 11 := ⟨5,by decide,by decide,by decide,by decide⟩
  exact ⟨hs,hr,ht,hp,hcap,hg,fun hc=>hc.2.2 hg⟩
#print axioms p32_even_five_new_rank_top_example0450
end RectangularH3.Backwards107
