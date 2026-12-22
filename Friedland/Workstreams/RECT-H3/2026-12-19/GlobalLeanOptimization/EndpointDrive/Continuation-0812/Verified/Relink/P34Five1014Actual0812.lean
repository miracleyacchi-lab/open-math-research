import G9FullCutP330615
import P33Five1014Actual0812
namespace RectangularH3.Backwards107
theorem five_10_14_p34_actual0812 :
    Strict 5 10 14 ∧ expected 5 10 14=26 ∧
      14=smallRankHigh0225 5 10 26 ∧ scopeAfterG9FullRankTop0615 5 10 14 ∧
      Cap scopeAfterG9FullRankTop0615 5 10 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p33_actual0812
  have hn : ¬thirdG9FullRankTopHit0615 5 10 14 := by
    rintro ⟨_,_,t,h6,ha,_,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_10_14_p34_actual0812
end RectangularH3.Backwards107
