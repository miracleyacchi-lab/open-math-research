import EvenGapCutP340615
import P34Five1216Actual0853
namespace RectangularH3.Backwards107
theorem five_12_16_p35_actual0853 :
    Strict 5 12 16 ∧ expected 5 12 16=31 ∧
      16=smallRankHigh0225 5 12 31 ∧ scopeAfterGapTwoEven0615 5 12 16 ∧
      Cap scopeAfterGapTwoEven0615 5 12 16 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p34_actual0853
  have hn : ¬fiveGapTwoEvenHit0615 5 12 16 := by
    rintro ⟨m,_,_,hb,hc⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_16_p35_actual0853
end RectangularH3.Backwards107
