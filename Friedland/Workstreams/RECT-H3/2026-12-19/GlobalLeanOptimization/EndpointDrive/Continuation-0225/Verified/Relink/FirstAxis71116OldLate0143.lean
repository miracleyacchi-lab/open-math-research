import FirstAxis71116OldEarly0143
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem first_axis_71116_old_late0143 :
    Strict 7 11 16 ∧ scopeAfterG29D2425660203 7 11 16 ∧
      Cap scopeAfterG29D2425660203 7 11 16 := by
  obtain ⟨hs,h0,_⟩ := first_axis_71116_old_early0143
  have hr : expected 7 11 16 = 39 := by decide +kernel
  have hcap (P : Scope) : Cap P 7 11 16 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 7 11 16 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 7 11 16 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 7 11 16 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 7 11 16 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,hcodd,_,_,_,_,_,_,_,_,_⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num at hcodd
    · norm_num [L] at hB hm
      have ht7 : t=7 := by omega
      subst t
      have hu4 : u≤4 := by omega
      interval_cases u <;> norm_num at hrank
    · norm_num [L] at hB hm
      have ht11 : t=11 := by omega
      subst t
      have hu6 : u≤6 := by omega
      interval_cases u <;> norm_num at hrank
  have h52 : ¬ mixedPencilActualHit2342 7 11 16 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,hcodd,_,_,_,_,_,_,_,_,_⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num at hcodd
    · norm_num [L] at hB hm hrank
      have ht7 : t=7 := by omega
      subst t
      omega
    · norm_num [L] at hB hm hrank
      have ht11 : t=11 := by omega
      subst t
      omega
  have h53 : ¬ d2Literal458Hit2342 7 11 16 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 7 11 16 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 7 11 16 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 7 11 16 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 7 11 16 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 7 11 16 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms first_axis_71116_old_late0143
end RectangularH3.Backwards107
