import GapTwoCutP320534
import P30Five812Actual0853
namespace RectangularH3.Backwards107
theorem five_8_12_p33_actual0853 :
    Strict 5 8 12 ∧ expected 5 8 12=21 ∧
      12=smallRankHigh0225 5 8 21 ∧ scopeAfterGapTwoOdd0534 5 8 12 ∧
      Cap scopeAfterGapTwoOdd0534 5 8 12 := by
  have five_8_12_p31_live0853 :
      Strict 5 8 12 ∧ expected 5 8 12=21 ∧ 12=smallRankHigh0225 5 8 21 ∧
        scopeAfterOddFiveBottom0411 5 8 12 ∧ Cap scopeAfterOddFiveBottom0411 5 8 12 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_8_12_p30_actual0853
    have hn : ¬fiveBottomOddHit0411 5 8 12 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_8_12_p32_live0853 :
      Strict 5 8 12 ∧ expected 5 8 12=21 ∧ 12=smallRankHigh0225 5 8 21 ∧
        scopeAfterEvenFiveBottom0450 5 8 12 ∧ Cap scopeAfterEvenFiveBottom0450 5 8 12 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_8_12_p31_live0853
    have hn : ¬fiveBottomEvenHit0411 5 8 12 := by
      rintro ⟨m,_,_,hb,hc⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_8_12_p33_live0853 :
      Strict 5 8 12 ∧ expected 5 8 12=21 ∧ 12=smallRankHigh0225 5 8 21 ∧
        scopeAfterGapTwoOdd0534 5 8 12 ∧ Cap scopeAfterGapTwoOdd0534 5 8 12 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_8_12_p32_live0853
    have hn : ¬fiveGapTwoOddHit0534 5 8 12 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  exact five_8_12_p33_live0853
#print axioms five_8_12_p33_actual0853
end RectangularH3.Backwards107
