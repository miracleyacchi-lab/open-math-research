import Five1112P30Live0411
import OddFiveCutP300411
namespace RectangularH3.Backwards107
theorem p31_odd_five_new_rank_top_example0411 :
    Strict 5 11 12 ∧ expected 5 11 12=26 ∧ 12=smallRankHigh0225 5 11 26 ∧
      scopeAfterGroupedShift0411 5 11 12 ∧ Cap scopeAfterGroupedShift0411 5 11 12 ∧
      fiveBottomOddHit0411 5 11 12 ∧ ¬scopeAfterOddFiveBottom0411 5 11 12 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_11_12_p30_live0411
  have hg : fiveBottomOddHit0411 5 11 12 := ⟨5,by decide,by decide,by decide,by decide⟩
  exact ⟨hs,hr,ht,hp,hcap,hg,fun hc=>hc.2.2 hg⟩
#print axioms p31_odd_five_new_rank_top_example0411
end RectangularH3.Backwards107
