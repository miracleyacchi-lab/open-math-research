import Five1315P31Live0534
import EvenFiveCutP310450
namespace RectangularH3.Backwards107

theorem five_13_15_p32_live0534 :
    Strict 5 13 15 ∧ expected 5 13 15=32 ∧ 15=smallRankHigh0225 5 13 32 ∧
      scopeAfterEvenFiveBottom0450 5 13 15 ∧ Cap scopeAfterEvenFiveBottom0450 5 13 15 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_13_15_p31_live0534
  have hn : ¬fiveBottomEvenHit0411 5 13 15 := by
    rintro ⟨m,_,_,hb,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_13_15_p32_live0534
end RectangularH3.Backwards107
