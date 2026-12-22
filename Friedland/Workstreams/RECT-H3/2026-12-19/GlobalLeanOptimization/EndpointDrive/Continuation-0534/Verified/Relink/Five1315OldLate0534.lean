import Five1315OldEarly0534
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem five_13_15_old_late0534 :
    Strict 5 13 15 ∧ scopeAfterG29D2425660203 5 13 15 ∧
      Cap scopeAfterG29D2425660203 5 13 15 := by
  obtain ⟨hs,h0,_⟩ := five_13_15_old_early0534
  have hr : expected 5 13 15 = 32 := by decide +kernel
  have hcap (P : Scope) : Cap P 5 13 15 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 5 13 15 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 5 13 15 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 5 13 15 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 5 13 15 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num [L] at hB ho hm
      omega
    · norm_num [L] at hB ho hm
      have ht5 : t=5 := by omega
      have hu2 : u≤2 := by omega
      interval_cases u <;> norm_num at hrank
    · norm_num [L] at hB he hm
      have ht13 : t=13 := by omega
      have hu6 : u≤6 := by omega
      interval_cases u <;> norm_num at hrank
  have h52 : ¬ mixedPencilActualHit2342 5 13 15 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num [L] at hB ho hm hrank
      omega
    · norm_num [L] at hB ho hm hrank
      omega
    · norm_num [L] at hB he hm hrank
      omega
  have h53 : ¬ d2Literal458Hit2342 5 13 15 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 5 13 15 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 5 13 15 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 5 13 15 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 5 13 15 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 5 13 15 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms five_13_15_old_late0534
end RectangularH3.Backwards107
