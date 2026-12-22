import EvenFiveCutP310450
import Band91LiveP310411
namespace RectangularH3.Backwards107

theorem band91_live_p32_0450 :
    Strict 13 13 91 ∧ scopeAfterEvenFiveBottom0450 13 13 91 ∧
       Cap scopeAfterEvenFiveBottom0450 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p31_0411
  have hnon : ¬fiveBottomEvenHit0411 13 13 91 := by
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  exact ⟨hs,⟨hp,hc,hnon⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms band91_live_p32_0450
end RectangularH3.Backwards107
