import Five1112P240411
import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107

theorem five_11_12_p26_live0411 :
    Strict 5 11 12 ∧ scopeAfterLowerOddBoundary0225 5 11 12 ∧
      Cap scopeAfterLowerOddBoundary0225 5 11 12 := by
  obtain ⟨hs,hp,hc⟩ := five_11_12_p24_live0411
  have hn : ¬evenOwnerTwoAltHit0143 5 11 12 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 5 11 12 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 5 11 12 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 5 11 12 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    omega
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

theorem five_11_12_p27_live0411 :
    Strict 5 11 12 ∧ scopeAfterNoncyclic79140258 5 11 12 ∧ Cap scopeAfterNoncyclic79140258 5 11 12 := by
  obtain ⟨hs,hp,hc⟩ := five_11_12_p26_live0411
  have hn : ¬noncyclic7914Hit0258 5 11 12 := by unfold noncyclic7914Hit0258; decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms five_11_12_p26_live0411
#print axioms five_11_12_p27_live0411
end RectangularH3.Backwards107
