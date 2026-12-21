import OfficialOddPencil2320
import PencilOddLiveP282320
import SmallSecondLiteral2320

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem odd_25_25_91_live_P29_2320 :
    Strict 25 25 91 ∧ scopeAfterSmallSecond2320 25 25 91 ∧ Cap scopeAfterSmallSecond2320 25 25 91 := by
  obtain ⟨hs,hp,hc⟩ := odd_25_25_91_live_P28_2320
  have hno : ¬ smallSecondActualHit2320 25 25 91 := by
    unfold smallSecondActualHit2320
    decide +kernel
  exact ⟨hs,⟨hp,hc,hno⟩,fun hu hn => hc hu hn.1⟩

theorem odd_25_25_91_hit_2320 : oddPencilActualHit2320 25 25 91 := by
  apply Or.inl
  refine ⟨by decide,by decide,9,5,?_⟩
  decide +kernel

theorem odd_25_25_91_excluded_2320 : ¬ scopeAfterOddPencil2320 25 25 91 :=
  fun h => h.2.2 odd_25_25_91_hit_2320

#print axioms odd_25_25_91_live_P29_2320
#print axioms odd_25_25_91_excluded_2320

theorem odd_25_26_69_live_P29_2320 :
    Strict 25 26 69 ∧ scopeAfterSmallSecond2320 25 26 69 ∧ Cap scopeAfterSmallSecond2320 25 26 69 := by
  obtain ⟨hs,hp,hc⟩ := odd_25_26_69_live_P28_2320
  have hno : ¬ smallSecondActualHit2320 25 26 69 := by
    unfold smallSecondActualHit2320
    decide +kernel
  exact ⟨hs,⟨hp,hc,hno⟩,fun hu hn => hc hu hn.1⟩

theorem odd_25_26_69_hit_2320 : oddPencilActualHit2320 25 26 69 := by
  apply Or.inl
  refine ⟨by decide,by decide,11,7,?_⟩
  decide +kernel

theorem odd_25_26_69_excluded_2320 : ¬ scopeAfterOddPencil2320 25 26 69 :=
  fun h => h.2.2 odd_25_26_69_hit_2320

#print axioms odd_25_26_69_live_P29_2320
#print axioms odd_25_26_69_excluded_2320

theorem band_not_odd_pencil_2320 : ¬ oddPencilActualHit2320 13 13 95 := by
  have hr : expected 13 13 95 = 135 := by decide +kernel
  unfold oddPencilActualHit2320
  simp only [hr]
  rintro (⟨_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,t,u,ht,_,hta,hm,hc,_,_⟩ | ⟨_,_,t,u,ht,_,hta,hm,hc,_,_⟩) <;>
    norm_num [L] at ht hta hm hc <;> omega

theorem g29_not_odd_pencil_2320 : ¬ oddPencilActualHit2320 25 47 75 := by
  have hr : expected 25 47 75 = 608 := by decide +kernel
  unfold oddPencilActualHit2320
  simp only [hr]
  rintro (⟨_,_,t,u,ht,ho,hta,hm,hc,_,_⟩ | ⟨_,_,t,u,ht,ho,hta,hm,hc,_,_⟩ | ⟨_,_,t,u,ht,ho,hta,hm,hc,_,_⟩) <;>
    norm_num [L] at ht hta hm hc <;> omega

theorem band_still_live_odd_pencil_2320 :
    scopeAfterOddPencil2320 13 13 95 ∧ Cap scopeAfterOddPencil2320 13 13 95 := by
  obtain ⟨hp,hc⟩ := band_still_live_small_second_2320
  exact ⟨⟨hp,hc,band_not_odd_pencil_2320⟩,fun hu hn => hc hu hn.1⟩

theorem g29_still_live_odd_pencil_2320 :
    scopeAfterOddPencil2320 25 47 75 ∧ Cap scopeAfterOddPencil2320 25 47 75 := by
  obtain ⟨hp,hc⟩ := g29_still_live_small_second_2320
  exact ⟨⟨hp,hc,g29_not_odd_pencil_2320⟩,fun hu hn => hc hu hn.1⟩

#print axioms band_still_live_odd_pencil_2320
#print axioms g29_still_live_odd_pencil_2320
#print axioms band_not_odd_pencil_2320
#print axioms g29_not_odd_pencil_2320
end RectangularH3.Backwards107
