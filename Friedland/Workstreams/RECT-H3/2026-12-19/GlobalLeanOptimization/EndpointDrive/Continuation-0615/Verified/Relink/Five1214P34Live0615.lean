import Five1214P33Live0615
import G9FullCutP330615
namespace RectangularH3.Backwards107

theorem five_12_14_p34_live0615 :
    Strict 5 12 14 ∧ expected 5 12 14=29 ∧
      14=smallRankHigh0225 5 12 29 ∧ scopeAfterG9FullRankTop0615 5 12 14 ∧
      Cap scopeAfterG9FullRankTop0615 5 12 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_14_p33_live0615
  have hn : ¬thirdG9FullRankTopHit0615 5 12 14 := by
    rintro ⟨_,_,t,h6,ha,_,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_14_p34_live0615
end RectangularH3.Backwards107
