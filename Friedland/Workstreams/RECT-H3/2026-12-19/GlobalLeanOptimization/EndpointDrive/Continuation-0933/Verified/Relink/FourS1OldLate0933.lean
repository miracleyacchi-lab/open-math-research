import FourS1OldEarly0933
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem four_10_24_old_late0933 :
    Strict 4 10 24 ∧ scopeAfterG29D2425660203 4 10 24 ∧
      Cap scopeAfterG29D2425660203 4 10 24 := by
  obtain ⟨hs,h0,_⟩ := four_10_24_old_early0933
  have hr : expected 4 10 24 = 27 := by decide +kernel
  have hcap (P : Scope) : Cap P 4 10 24 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 4 10 24 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 4 10 24 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 4 10 24 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 4 10 24 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,hc,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num at hc
    · norm_num at hc
    · norm_num at hc
  have h52 : ¬ mixedPencilActualHit2342 4 10 24 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,hc,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num at hc
    · norm_num at hc
    · norm_num at hc
  have h53 : ¬ d2Literal458Hit2342 4 10 24 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 4 10 24 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 4 10 24 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 4 10 24 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 4 10 24 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 4 10 24 := by unfold fixedD242566Hit0203; decide +kernel
  refine ⟨hs,?_,hcap _⟩
  refine ⟨?_,hcap _,h58⟩
  refine ⟨?_,hcap _,h57⟩
  refine ⟨?_,hcap _,h56⟩
  refine ⟨?_,hcap _,h55⟩
  refine ⟨?_,hcap _,h54⟩
  refine ⟨?_,hcap _,h53⟩
  refine ⟨?_,hcap _,h52⟩
  refine ⟨?_,hcap _,h51⟩
  refine ⟨?_,hcap _,h50⟩
  refine ⟨?_,hcap _,h49⟩
  exact ⟨h0,hcap _,h48⟩

#print axioms four_10_24_old_late0933
end RectangularH3.Backwards107
