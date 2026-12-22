import FirstAxis41418OldEarly0143
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem first_axis_41418_old_late0143 :
    Strict 4 14 18 ∧ scopeAfterG29D2425660203 4 14 18 ∧
      Cap scopeAfterG29D2425660203 4 14 18 := by
  obtain ⟨hs,h0,_⟩ := first_axis_41418_old_early0143
  have hr : expected 4 14 18 = 30 := by decide +kernel
  have hcap (P : Scope) : Cap P 4 14 18 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 4 14 18 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 4 14 18 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 4 14 18 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 4 14 18 := by
    unfold oddPencilActualHit2320 OddGate2320
    rintro (⟨_,h, _⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩) <;> norm_num at h
  have h52 : ¬ mixedPencilActualHit2342 4 14 18 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    rintro (⟨_,_,h, _⟩ | ⟨_,_,h,_⟩ | ⟨_,_,h,_⟩) <;> norm_num at h
  have h53 : ¬ d2Literal458Hit2342 4 14 18 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 4 14 18 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 4 14 18 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 4 14 18 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 4 14 18 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 4 14 18 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms first_axis_41418_old_late0143
end RectangularH3.Backwards107
