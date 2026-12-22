import EvenOwnerTwoAltCut0143
import Band91LiveP240058
namespace RectangularH3.Backwards107
theorem band91_live_p25_early0143 :
    Strict 13 13 91 ∧ scopeAfterEvenOwnerTwoAlt0143 13 13 91 ∧
      Cap scopeAfterEvenOwnerTwoAlt0143 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p24_0058
  have hn : ¬evenOwnerTwoAltHit0143 13 13 91 := by
    rintro ⟨h,m,hh,hm,ha,hb,hc,hr⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_p25_early0143
end RectangularH3.Backwards107
