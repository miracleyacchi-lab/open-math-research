import GapTwoCutP320534
import Band91LiveP320450
namespace RectangularH3.Backwards107

theorem band91_live_p33_0534 :
    Strict 13 13 91 ∧ scopeAfterGapTwoOdd0534 13 13 91 ∧
       Cap scopeAfterGapTwoOdd0534 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p32_0450
  have hnon : ¬fiveGapTwoOddHit0534 13 13 91 := by
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  exact ⟨hs,⟨hp,hc,hnon⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms band91_live_p33_0534
end RectangularH3.Backwards107
