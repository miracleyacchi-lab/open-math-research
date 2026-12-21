import OfficialMixedThree2342
import OfficialD24x5x82342
import D2Live4x5x82342

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem d2_4_5_8_not_mixed_2342 : ¬ mixedPencilActualHit2342 4 5 8 := by
  have hR : expected 4 5 8 = 11 := by decide +kernel
  unfold mixedPencilActualHit2342
  simp only [hR]
  rintro (⟨_,_,ho,_⟩ |
    ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ |
    ⟨_,_,ho,_⟩)
  · norm_num at ho
  · norm_num [L] at hu huA
    omega
  · norm_num at ho

theorem d2_4_5_8_live_after_mixed_2342 :
    Strict 4 5 8 ∧ scopeAfterMixedThree2342 4 5 8 ∧ Cap scopeAfterMixedThree2342 4 5 8 := by
  obtain ⟨hs,hp,hc⟩ := d2_4_5_8_live_p30_2342
  exact ⟨hs,⟨hp,hc,d2_4_5_8_not_mixed_2342⟩,fun hu hn => hc hu hn.1⟩

abbrev scopeAfterMixedD2Literal2342 := afterHit scopeAfterMixedThree2342 d2Literal458Hit2342

theorem official_after_mixed_d2_literal_2342 : H3Exact ↔ Ends scopeAfterMixedD2Literal2342 :=
  official_after_mixed_three_2342.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_d2_literal_458_2342)).trans all_iff_ends)

theorem d2_4_5_8_excluded_after_mixed_2342 :
    ¬ scopeAfterMixedD2Literal2342 4 5 8 :=
  fun h => h.2.2 rfl
#print axioms d2_4_5_8_live_after_mixed_2342
#print axioms official_after_mixed_d2_literal_2342
#print axioms d2_4_5_8_excluded_after_mixed_2342
end RectangularH3.Backwards107
