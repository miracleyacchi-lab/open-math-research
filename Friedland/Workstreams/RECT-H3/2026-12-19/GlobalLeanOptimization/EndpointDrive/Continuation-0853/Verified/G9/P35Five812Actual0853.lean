import EvenGapCutP340615
import P34Five812Actual0853
namespace RectangularH3.Backwards107
theorem five_8_12_p35_actual0853 :
    Strict 5 8 12 ∧ expected 5 8 12=21 ∧
      12=smallRankHigh0225 5 8 21 ∧ scopeAfterGapTwoEven0615 5 8 12 ∧
      Cap scopeAfterGapTwoEven0615 5 8 12 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_8_12_p34_actual0853
  have hn : ¬fiveGapTwoEvenHit0615 5 8 12 := by
    rintro ⟨m,_,_,hb,hc⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_8_12_p35_actual0853
end RectangularH3.Backwards107
