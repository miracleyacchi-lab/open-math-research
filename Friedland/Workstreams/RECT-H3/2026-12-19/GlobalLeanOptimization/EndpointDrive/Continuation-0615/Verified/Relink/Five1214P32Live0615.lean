import Five1214P31Live0615
import EvenFiveCutP310450
namespace RectangularH3.Backwards107

theorem five_12_14_p32_live0615 :
    Strict 5 12 14 ∧ expected 5 12 14=29 ∧ 14=smallRankHigh0225 5 12 29 ∧
      scopeAfterEvenFiveBottom0450 5 12 14 ∧ Cap scopeAfterEvenFiveBottom0450 5 12 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_14_p31_live0615
  have hn : ¬fiveBottomEvenHit0411 5 12 14 := by
    rintro ⟨m,_,_,hb,hc⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_14_p32_live0615
end RectangularH3.Backwards107
