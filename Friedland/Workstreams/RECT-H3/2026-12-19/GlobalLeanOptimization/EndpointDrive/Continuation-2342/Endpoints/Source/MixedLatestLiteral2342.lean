import OfficialMixedThree2342
import MixedLiveP302342
import OddPencilLatestLiteral2320

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem mixed_37_65_109_hit_2342 : mixedPencilActualHit2342 37 65 109 := by
  apply Or.inl
  refine ⟨by decide,by decide,by decide,23,12,?_⟩
  decide +kernel

theorem mixed_18_23_28_hit_2342 : mixedPencilActualHit2342 18 23 28 := by
  apply Or.inr
  apply Or.inl
  refine ⟨by decide,by decide,by decide,15,8,?_⟩
  decide +kernel

theorem mixed_37_65_109_excluded_2342 : ¬ scopeAfterMixedThree2342 37 65 109 :=
  fun h => h.2.2 mixed_37_65_109_hit_2342

theorem mixed_18_23_28_excluded_2342 : ¬ scopeAfterMixedThree2342 18 23 28 :=
  fun h => h.2.2 mixed_18_23_28_hit_2342

theorem band_not_mixed_three_2342 : ¬ mixedPencilActualHit2342 13 13 95 := by
  have hr : expected 13 13 95 = 135 := by decide +kernel
  unfold mixedPencilActualHit2342
  simp only [hr]
  rintro (⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩) <;>
    norm_num [L] at ht hta hm hc <;> omega

theorem g29_not_mixed_three_2342 : ¬ mixedPencilActualHit2342 25 47 75 := by
  have hr : expected 25 47 75 = 608 := by decide +kernel
  unfold mixedPencilActualHit2342
  simp only [hr]
  rintro (⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,_,t,u,ht,_,hta,hm,hc,_,_⟩) <;>
    norm_num [L] at ht hta hm hc <;> omega

theorem band_still_live_mixed_three_2342 :
    scopeAfterMixedThree2342 13 13 95 ∧ Cap scopeAfterMixedThree2342 13 13 95 := by
  obtain ⟨hp,hc⟩ := band_still_live_odd_pencil_2320
  exact ⟨⟨hp,hc,band_not_mixed_three_2342⟩,fun hu hn => hc hu hn.1⟩

theorem g29_still_live_mixed_three_2342 :
    scopeAfterMixedThree2342 25 47 75 ∧ Cap scopeAfterMixedThree2342 25 47 75 := by
  obtain ⟨hp,hc⟩ := g29_still_live_odd_pencil_2320
  exact ⟨⟨hp,hc,g29_not_mixed_three_2342⟩,fun hu hn => hc hu hn.1⟩

#print axioms mixed_37_65_109_excluded_2342
#print axioms mixed_18_23_28_excluded_2342
#print axioms band_still_live_mixed_three_2342
#print axioms g29_still_live_mixed_three_2342
end RectangularH3.Backwards107
