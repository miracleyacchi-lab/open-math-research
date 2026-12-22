import FirstAxis557OldEarly0058
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem first_axis_557_old_late0058 :
    Strict 5 5 7 ∧ scopeAfterG29D2425660203 5 5 7 ∧
      Cap scopeAfterG29D2425660203 5 5 7 := by
  obtain ⟨hs,h0,_⟩ := first_axis_557_old_early0058
  have hr : expected 5 5 7 = 12 := by decide +kernel
  have hcap (P : Scope) : Cap P 5 5 7 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 5 5 7 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 5 5 7 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 5 5 7 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 5 5 7 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num [L] at hB hm
      omega
    all_goals
      norm_num [L] at hB hm
      have ht5 : t = 5 := by omega
      subst t
      have hu2 : u ≤ 2 := by omega
      interval_cases u <;> norm_num at hrank
  have h52 : ¬ mixedPencilActualHit2342 5 5 7 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num [L] at hB hm hrank
      have ht5 : t = 5 := by omega
      subst t
      have hu0 : u = 0 := by omega
      subst u
      omega
    all_goals
      norm_num [L] at hB hm hrank
      have ht5 : t = 5 := by omega
      have hu2 : u ≤ 2 := by omega
      omega
  have h53 : ¬ d2Literal458Hit2342 5 5 7 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 5 5 7 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 5 5 7 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 5 5 7 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 5 5 7 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 5 5 7 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms first_axis_557_old_late0058
end RectangularH3.Backwards107
