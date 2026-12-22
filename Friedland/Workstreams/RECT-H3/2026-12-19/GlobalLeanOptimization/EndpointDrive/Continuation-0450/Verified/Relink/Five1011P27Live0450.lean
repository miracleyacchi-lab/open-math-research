import Five1011P240450
import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107

theorem five_10_11_p26_live0450 :
    Strict 5 10 11 ∧ scopeAfterLowerOddBoundary0225 5 10 11 ∧
      Cap scopeAfterLowerOddBoundary0225 5 10 11 := by
  obtain ⟨hs,hp,hc⟩ := five_10_11_p24_live0450
  have hn : ¬evenOwnerTwoAltHit0143 5 10 11 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 5 10 11 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 5 10 11 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 5 10 11 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    omega
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

theorem five_10_11_p27_live0450 :
    Strict 5 10 11 ∧ scopeAfterNoncyclic79140258 5 10 11 ∧ Cap scopeAfterNoncyclic79140258 5 10 11 := by
  obtain ⟨hs,hp,hc⟩ := five_10_11_p26_live0450
  have hn : ¬noncyclic7914Hit0258 5 10 11 := by unfold noncyclic7914Hit0258; decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
#print axioms five_10_11_p26_live0450
#print axioms five_10_11_p27_live0450
end RectangularH3.Backwards107
