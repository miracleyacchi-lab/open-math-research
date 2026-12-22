import FirstAxis72736P240338
import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107

theorem seven_27_36_p26_live0338 :
    Strict 7 27 36 ∧ scopeAfterLowerOddBoundary0225 7 27 36 ∧
      Cap scopeAfterLowerOddBoundary0225 7 27 36 := by
  obtain ⟨hs,hp,hc⟩ := seven_27_36_p24_live0338
  have hn : ¬evenOwnerTwoAltHit0143 7 27 36 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 7 27 36 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 7 27 36 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 7 27 36 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    omega
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

theorem seven_27_36_p27_live0338 :
    Strict 7 27 36 ∧ scopeAfterNoncyclic79140258 7 27 36 ∧ Cap scopeAfterNoncyclic79140258 7 27 36 := by
  obtain ⟨hs,hp,hc⟩ := seven_27_36_p26_live0338
  have hn : ¬noncyclic7914Hit0258 7 27 36 := by unfold noncyclic7914Hit0258; decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms seven_27_36_p26_live0338
#print axioms seven_27_36_p27_live0338
end RectangularH3.Backwards107
