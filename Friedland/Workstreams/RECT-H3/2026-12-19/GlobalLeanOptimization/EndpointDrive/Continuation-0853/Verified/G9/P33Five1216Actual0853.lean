import GapTwoCutP320534
import P30Five1216Actual0853
namespace RectangularH3.Backwards107
theorem five_12_16_p33_actual0853 :
    Strict 5 12 16 ∧ expected 5 12 16=31 ∧
      16=smallRankHigh0225 5 12 31 ∧ scopeAfterGapTwoOdd0534 5 12 16 ∧
      Cap scopeAfterGapTwoOdd0534 5 12 16 := by
  have five_12_16_p31_live0853 :
      Strict 5 12 16 ∧ expected 5 12 16=31 ∧ 16=smallRankHigh0225 5 12 31 ∧
        scopeAfterOddFiveBottom0411 5 12 16 ∧ Cap scopeAfterOddFiveBottom0411 5 12 16 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p30_actual0853
    have hn : ¬fiveBottomOddHit0411 5 12 16 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_12_16_p32_live0853 :
      Strict 5 12 16 ∧ expected 5 12 16=31 ∧ 16=smallRankHigh0225 5 12 31 ∧
        scopeAfterEvenFiveBottom0450 5 12 16 ∧ Cap scopeAfterEvenFiveBottom0450 5 12 16 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p31_live0853
    have hn : ¬fiveBottomEvenHit0411 5 12 16 := by
      rintro ⟨m,_,_,hb,hc⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_12_16_p33_live0853 :
      Strict 5 12 16 ∧ expected 5 12 16=31 ∧ 16=smallRankHigh0225 5 12 31 ∧
        scopeAfterGapTwoOdd0534 5 12 16 ∧ Cap scopeAfterGapTwoOdd0534 5 12 16 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p32_live0853
    have hn : ¬fiveGapTwoOddHit0534 5 12 16 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  exact five_12_16_p33_live0853
#print axioms five_12_16_p33_actual0853
end RectangularH3.Backwards107
