import FirstAxis78292P240338
import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107

theorem first_axis_seven_82_92_p26_live0338 :
    Strict 7 82 92 ∧ scopeAfterLowerOddBoundary0225 7 82 92 ∧
      Cap scopeAfterLowerOddBoundary0225 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_p24_live0338
  have hn : ¬evenOwnerTwoAltHit0143 7 82 92 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 7 82 92 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 7 82 92 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 7 82 92 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    omega
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

theorem first_axis_seven_82_92_p27_live0338 :
    Strict 7 82 92 ∧ scopeAfterNoncyclic79140258 7 82 92 ∧ Cap scopeAfterNoncyclic79140258 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_p26_live0338
  have hn : ¬noncyclic7914Hit0258 7 82 92 := by unfold noncyclic7914Hit0258; decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms first_axis_seven_82_92_p26_live0338
#print axioms first_axis_seven_82_92_p27_live0338
end RectangularH3.Backwards107
