import FirstAxis75564P240411
import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107

theorem seven_55_64_p26_live0411 :
    Strict 7 55 64 ∧ scopeAfterLowerOddBoundary0225 7 55 64 ∧
      Cap scopeAfterLowerOddBoundary0225 7 55 64 := by
  obtain ⟨hs,hp,hc⟩ := seven_55_64_p24_live0411
  have hn : ¬evenOwnerTwoAltHit0143 7 55 64 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 7 55 64 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 7 55 64 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 7 55 64 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    omega
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

theorem seven_55_64_p27_live0411 :
    Strict 7 55 64 ∧ scopeAfterNoncyclic79140258 7 55 64 ∧ Cap scopeAfterNoncyclic79140258 7 55 64 := by
  obtain ⟨hs,hp,hc⟩ := seven_55_64_p26_live0411
  have hn : ¬noncyclic7914Hit0258 7 55 64 := by unfold noncyclic7914Hit0258; decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms seven_55_64_p26_live0411
#print axioms seven_55_64_p27_live0411
end RectangularH3.Backwards107
