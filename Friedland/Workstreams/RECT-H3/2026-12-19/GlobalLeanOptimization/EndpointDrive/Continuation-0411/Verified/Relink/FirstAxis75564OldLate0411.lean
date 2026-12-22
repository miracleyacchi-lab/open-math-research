import FirstAxis75564OldEarly0411
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem seven_55_64_old_late0411 :
    Strict 7 55 64 ∧ scopeAfterG29D2425660203 7 55 64 ∧
      Cap scopeAfterG29D2425660203 7 55 64 := by
  obtain ⟨hs,h0,_⟩ := seven_55_64_old_early0411
  have hr : expected 7 55 64 = 199 := by decide +kernel
  have hcap (P : Scope) : Cap P 7 55 64 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 7 55 64 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 7 55 64 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 7 55 64 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 7 55 64 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,hc,_,_,_,_,_,_,_,_,_⟩ |
      ⟨_,hc,w1,w2,h3,ho,hw,hnum,hbal,hw2,hlast⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num at hc
    · norm_num [L] at hbal
      omega
    · norm_num [L] at hB ha
      omega
  have h52 : ¬ mixedPencilActualHit2342 7 55 64 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,hc,_,_,_,_,_,_,_,_⟩ |
      ⟨_,_,hc,w1,w2,h3,ho,hw,hnum,hbal,hw2,hlast⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num at hc
    · norm_num [L] at hbal
      omega
    · norm_num [L] at hB ha
      omega
  have h53 : ¬ d2Literal458Hit2342 7 55 64 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 7 55 64 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 7 55 64 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 7 55 64 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 7 55 64 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 7 55 64 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms seven_55_64_old_late0411
end RectangularH3.Backwards107
