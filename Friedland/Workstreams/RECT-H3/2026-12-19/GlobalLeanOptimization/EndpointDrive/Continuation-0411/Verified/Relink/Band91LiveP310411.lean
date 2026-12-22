import OddFiveCutP300411
import Band91LiveP300411
namespace RectangularH3.Backwards107

theorem band91_live_p31_0411 :
    Strict 13 13 91 ∧ scopeAfterOddFiveBottom0411 13 13 91 ∧
       Cap scopeAfterOddFiveBottom0411 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p30_0411
  have hnon : ¬fiveBottomOddHit0411 13 13 91 := by
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  exact ⟨hs,⟨hp,hc,hnon⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms band91_live_p31_0411
end RectangularH3.Backwards107
