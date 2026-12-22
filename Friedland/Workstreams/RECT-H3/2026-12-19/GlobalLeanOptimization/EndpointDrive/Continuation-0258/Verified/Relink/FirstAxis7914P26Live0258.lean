import FirstAxis7914P240258
import LowerOddBoundaryCutP250225
namespace RectangularH3.Backwards107

theorem first_axis_7914_p26_live0258 :
    Strict 7 9 14 ∧ scopeAfterLowerOddBoundary0225 7 9 14 ∧
      Cap scopeAfterLowerOddBoundary0225 7 9 14 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_7914_p24_live0258
  have hn : ¬evenOwnerTwoAltHit0143 7 9 14 := by
    rintro ⟨h,m,_,_,ha,_,_,_⟩
    omega
  have hp25 : scopeAfterEvenOwnerTwoAlt0143 7 9 14 := ⟨hp,hc,hn⟩
  have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 7 9 14 := fun hu hnext=>hc hu hnext.1
  have hn26 : ¬lowerOddBoundaryHit0225 7 9 14 := by
    rintro ⟨h,m,_,he,ha,hb,_⟩
    have hh : h=3 := by omega
    have hm : m=4 := by omega
    subst h
    subst m
    norm_num at he
  exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩

#print axioms first_axis_7914_p26_live0258
end RectangularH3.Backwards107
