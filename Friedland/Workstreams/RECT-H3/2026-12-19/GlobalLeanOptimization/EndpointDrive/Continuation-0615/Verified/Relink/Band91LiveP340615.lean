import G9FullCutP330615
import Band91LiveP330534
namespace RectangularH3.Backwards107

theorem band91_live_p34_0615 :
    Strict 13 13 91 ∧ scopeAfterG9FullRankTop0615 13 13 91 ∧
       Cap scopeAfterG9FullRankTop0615 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p33_0534
  have hnon : ¬thirdG9FullRankTopHit0615 13 13 91 := by
    rintro ⟨_,_,t,ht,ha,hgap,_⟩
    have ht6 : t = 6 := by omega
    subst t
    have hab : deficit 13 13 91 ≠ 6 * (L 13 13 - 6 + 1) := by decide
    exact hab hgap
  exact ⟨hs,⟨hp,hc,hnon⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms band91_live_p34_0615
end RectangularH3.Backwards107
