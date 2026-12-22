import Band91LiveAfterBelow92113
import FirstAxis10BelowSplitCut2113
namespace RectangularH3.Backwards107
theorem band91_live_after_below10_2113 :
    Strict 13 13 91 ∧ scopeAfterFirstAxis10BelowSplit2113 13 13 91 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_below9_2113
  have hn : ¬firstAxis10BelowSplitHit2113 13 13 91 := by
    rintro ⟨m,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_after_below10_2113
end RectangularH3.Backwards107
