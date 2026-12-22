import Five1315P32Live0534
import GapTwoCutP320534
namespace RectangularH3.Backwards107
theorem p33_gap_two_new_rank_top_example0534 :
    Strict 5 13 15 ∧ expected 5 13 15=32 ∧ 15=smallRankHigh0225 5 13 32 ∧
      scopeAfterEvenFiveBottom0450 5 13 15 ∧ Cap scopeAfterEvenFiveBottom0450 5 13 15 ∧
      fiveGapTwoOddHit0534 5 13 15 ∧ ¬scopeAfterGapTwoOdd0534 5 13 15 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_13_15_p32_live0534
  have hg : fiveGapTwoOddHit0534 5 13 15 := ⟨6,by decide,by decide,by decide,by decide⟩
  exact ⟨hs,hr,ht,hp,hcap,hg,fun hc=>hc.2.2 hg⟩
#print axioms p33_gap_two_new_rank_top_example0534
end RectangularH3.Backwards107
