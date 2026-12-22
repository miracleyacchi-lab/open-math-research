import Five1011P30Live0450
import OddFiveCutP300411
namespace RectangularH3.Backwards107
theorem five_10_11_p31_live0450 :
    Strict 5 10 11 ∧ expected 5 10 11=23 ∧ 11=smallRankHigh0225 5 10 23 ∧
      scopeAfterOddFiveBottom0411 5 10 11 ∧ Cap scopeAfterOddFiveBottom0411 5 10 11 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_11_p30_live0450
  have hn : ¬fiveBottomOddHit0411 5 10 11 := by
    rintro ⟨m,_,_,hb,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_10_11_p31_live0450
end RectangularH3.Backwards107
