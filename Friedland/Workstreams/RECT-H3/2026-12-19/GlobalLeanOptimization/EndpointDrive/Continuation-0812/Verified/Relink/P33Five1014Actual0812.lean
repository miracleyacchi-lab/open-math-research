import GapTwoCutP320534
import P30Five1014Actual0812
namespace RectangularH3.Backwards107
theorem five_10_14_p33_actual0812 :
    Strict 5 10 14 ∧ expected 5 10 14=26 ∧
      14=smallRankHigh0225 5 10 26 ∧ scopeAfterGapTwoOdd0534 5 10 14 ∧
      Cap scopeAfterGapTwoOdd0534 5 10 14 := by
  have five_10_14_p31_live0711 :
      Strict 5 10 14 ∧ expected 5 10 14=26 ∧ 14=smallRankHigh0225 5 10 26 ∧
        scopeAfterOddFiveBottom0411 5 10 14 ∧ Cap scopeAfterOddFiveBottom0411 5 10 14 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p30_actual0812
    have hn : ¬fiveBottomOddHit0411 5 10 14 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_10_14_p32_live0711 :
      Strict 5 10 14 ∧ expected 5 10 14=26 ∧ 14=smallRankHigh0225 5 10 26 ∧
        scopeAfterEvenFiveBottom0450 5 10 14 ∧ Cap scopeAfterEvenFiveBottom0450 5 10 14 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p31_live0711
    have hn : ¬fiveBottomEvenHit0411 5 10 14 := by
      rintro ⟨m,_,_,hb,hc⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  have five_10_14_p33_live0711 :
      Strict 5 10 14 ∧ expected 5 10 14=26 ∧ 14=smallRankHigh0225 5 10 26 ∧
        scopeAfterGapTwoOdd0534 5 10 14 ∧ Cap scopeAfterGapTwoOdd0534 5 10 14 := by
    obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p32_live0711
    have hn : ¬fiveGapTwoOddHit0534 5 10 14 := by
      rintro ⟨m,_,_,hb,_⟩
      omega
    exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
  exact five_10_14_p33_live0711
#print axioms five_10_14_p33_actual0812
end RectangularH3.Backwards107
