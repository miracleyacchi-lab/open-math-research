import LowerOddBoundaryCutP250225
import Band91LiveP25Early0143
namespace RectangularH3.Backwards107
theorem band91_live_p26_0225 :
    Strict 13 13 91 ∧ scopeAfterLowerOddBoundary0225 13 13 91 ∧
      Cap scopeAfterLowerOddBoundary0225 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p25_early0143
  have hn : ¬lowerOddBoundaryHit0225 13 13 91 := by
    rintro ⟨h,m,hh,hm,ha,hb,hc'⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_p26_0225
end RectangularH3.Backwards107
