import G9FullCutP330615
import P33Five1216Actual0853
namespace RectangularH3.Backwards107
theorem five_12_16_p34_actual0853 :
    Strict 5 12 16 ∧ expected 5 12 16=31 ∧
      16=smallRankHigh0225 5 12 31 ∧ scopeAfterG9FullRankTop0615 5 12 16 ∧
      Cap scopeAfterG9FullRankTop0615 5 12 16 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p33_actual0853
  have hn : ¬thirdG9FullRankTopHit0615 5 12 16 := by
    rintro ⟨_,_,t,h6,ha,_,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_16_p34_actual0853
end RectangularH3.Backwards107
