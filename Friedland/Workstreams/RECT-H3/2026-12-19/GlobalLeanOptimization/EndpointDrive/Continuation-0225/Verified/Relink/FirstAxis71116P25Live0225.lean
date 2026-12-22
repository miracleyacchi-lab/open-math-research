import FirstAxis71116P240143
import EvenOwnerTwoAltCut0143
namespace RectangularH3.Backwards107
theorem first_axis_71116_p25_live0225 :
    Strict 7 11 16 ∧ scopeAfterEvenOwnerTwoAlt0143 7 11 16 ∧
      Cap scopeAfterEvenOwnerTwoAlt0143 7 11 16 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_71116_p24_live0143
  have hn : ¬evenOwnerTwoAltHit0143 7 11 16 := by
    rintro ⟨h,m,hh,hm,ha,hb,hc,hr⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms first_axis_71116_p25_live0225
end RectangularH3.Backwards107
