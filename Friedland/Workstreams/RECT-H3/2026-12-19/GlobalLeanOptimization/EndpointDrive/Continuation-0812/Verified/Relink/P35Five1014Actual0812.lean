import EvenGapCutP340615
import P34Five1014Actual0812
namespace RectangularH3.Backwards107
theorem five_10_14_p35_actual0812 :
    Strict 5 10 14 ∧ expected 5 10 14=26 ∧
      14=smallRankHigh0225 5 10 26 ∧ scopeAfterGapTwoEven0615 5 10 14 ∧
      Cap scopeAfterGapTwoEven0615 5 10 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p34_actual0812
  have hn : ¬fiveGapTwoEvenHit0615 5 10 14 := by
    rintro ⟨m,_,_,hb,hc⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_10_14_p35_actual0812
end RectangularH3.Backwards107
