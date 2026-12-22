import Five1214P30Live0615
import OddFiveCutP300411
namespace RectangularH3.Backwards107
theorem five_12_14_p31_live0615 :
    Strict 5 12 14 ∧ expected 5 12 14=29 ∧ 14=smallRankHigh0225 5 12 29 ∧
      scopeAfterOddFiveBottom0411 5 12 14 ∧ Cap scopeAfterOddFiveBottom0411 5 12 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_14_p30_live0615
  have hn : ¬fiveBottomOddHit0411 5 12 14 := by
    rintro ⟨m,_,_,hb,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_14_p31_live0615
end RectangularH3.Backwards107
