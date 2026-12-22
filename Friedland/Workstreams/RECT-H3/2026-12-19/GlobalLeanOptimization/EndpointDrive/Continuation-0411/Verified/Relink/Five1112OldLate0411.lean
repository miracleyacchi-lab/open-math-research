import Five1112OldEarly0411
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
theorem five_11_12_old_late0411 :
    Strict 5 11 12 ∧ scopeAfterG29D2425660203 5 11 12 ∧
      Cap scopeAfterG29D2425660203 5 11 12 := by
  obtain ⟨hs,h0,_⟩ := five_11_12_old_early0411
  have hr : expected 5 11 12 = 26 := by decide +kernel
  have hcap (P : Scope) : Cap P 5 11 12 := fun _ _ => by decide +kernel
  have h48 : ¬ secondActualHit2258 5 11 12 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 5 11 12 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 5 11 12 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 5 11 12 := by
    unfold oddPencilActualHit2320 OddGate2320
    simp only [hr]
    rintro (⟨_,hc,_,_,_,_,_,_,_,_,_⟩ |
      ⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
      ⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
    · norm_num at hc
    · norm_num [L] at hB hm
      have htu : t=5 ∧ u≤1 := by omega
      have hu0 : 4≤5-u ∧ 11≤12-u := by omega
      have hh := Nat.mul_le_mul hu0.1 hu0.2
      omega
    · norm_num [L] at hB hm
      have htu : t=11 ∧ u≤4 := by omega
      have hu0 : 7≤11-u ∧ 8≤12-u := by omega
      have hh := Nat.mul_le_mul hu0.1 hu0.2
      omega
  have h52 : ¬ mixedPencilActualHit2342 5 11 12 := by
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [hr]
    rintro (⟨_,_,hc,_,_,_,_,_,_,_,_,_⟩ |
      ⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
      ⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
    · norm_num at hc
    · norm_num [L] at hrank hU
      omega
    · norm_num [L] at hrank hU
      omega
  have h53 : ¬ d2Literal458Hit2342 5 11 12 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 5 11 12 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 5 11 12 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 5 11 12 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 5 11 12 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 5 11 12 := by unfold fixedD242566Hit0203; decide +kernel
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

#print axioms five_11_12_old_late0411
end RectangularH3.Backwards107
