import Five1214P32Live0615
import GapTwoCutP320534
namespace RectangularH3.Backwards107

theorem five_12_14_p33_live0615 :
    Strict 5 12 14 ∧ expected 5 12 14=29 ∧ 14=smallRankHigh0225 5 12 29 ∧
      scopeAfterGapTwoOdd0534 5 12 14 ∧ Cap scopeAfterGapTwoOdd0534 5 12 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_14_p32_live0615
  have hn : ¬fiveGapTwoOddHit0534 5 12 14 := by
    rintro ⟨m,_,_,hb,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_14_p33_live0615
end RectangularH3.Backwards107
