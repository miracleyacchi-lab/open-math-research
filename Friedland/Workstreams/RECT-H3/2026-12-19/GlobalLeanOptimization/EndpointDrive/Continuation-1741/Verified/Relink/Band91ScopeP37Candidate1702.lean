import OfficialD2AfterG290203
import Band91Scope1104Candidate1702

namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000

/-- Pending scope check only: no GridSpan claim for this new representative. -/
theorem band91_original_p37_live_1702 :
    Strict 13 13 91 ∧ scopeAfterG29D2425660203 13 13 91 ∧
      Cap scopeAfterG29D2425660203 13 13 91 := by
  obtain ⟨hs,h0,_⟩ := band91_live_at_1104_1702
  have hr : expected 13 13 91 = 134 := by decide +kernel
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  have h39 : ¬ higherWideSqrtHit1828 13 13 91 := by
    intro h
    exact (by decide : ¬ 350 ≤ 13) h.1
  have h40 : ¬ sharedSpineCase3aHighHit0848 13 13 91 := by
    norm_num [sharedSpineCase3aHighHit0848,L,deficit,hr]
  have h41 : ¬ higherStaticBudgetHit2018 13 13 91 := by
    rintro ⟨k,n,B,hk,hB,_,_,_,_,hE,_,_,_,_,_⟩
    norm_num [deficit,hr] at hE
    omega
  have h42 : ¬ wingA17Next5Hit2018 13 13 91 := by norm_num [wingA17Next5Hit2018]
  have h43 : ¬ wingA17Next6Hit2018 13 13 91 := by norm_num [wingA17Next6Hit2018]
  have h44 : ¬ wingA17LastHit2232 13 13 91 := by norm_num [wingA17LastHit2232]
  have h45 : ¬ balancedQuotaHit2232 13 13 91 := by
    intro h
    exact (by decide : ¬ 25 ≤ 13) h.1
  have h46 : ¬ d8PaperHit2232 13 13 91 := by norm_num [d8PaperHit2232,hr]
  have h47 : ¬ adaptiveBalancedQuotaHit2258 13 13 91 := by
    intro h
    exact (by decide : ¬ 25 ≤ 13) h.1
  have h48 : ¬ secondActualHit2258 13 13 91 := by
    norm_num [secondActualHit2258,oddSecondActualHit2258,integerSecondActualHit2258,L,deficit,hr]
  have h49 : ¬ remainderActualHit2258 13 13 91 := by
    norm_num [remainderActualHit2258,L,deficit,hr]
  have h50 : ¬ smallSecondActualHit2320 13 13 91 := by
    norm_num [smallSecondActualHit2320,L,deficit,hr]
  have h51 : ¬ oddPencilActualHit2320 13 13 91 := by
    unfold oddPencilActualHit2320
    simp only [hr]
    rintro (⟨_,_,t,u,ht,_,ha,hm,hb,_,_⟩ | ⟨_,_,t,u,ht,_,ha,hm,hb,_,_⟩ |
      ⟨_,_,t,u,ht,_,ha,hm,hb,_,_⟩) <;>
      norm_num [L] at hm hb ha <;> omega
  have h52 : ¬ mixedPencilActualHit2342 13 13 91 := by
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,_,ha,hm,hb,_,hh⟩ | ⟨_,_,_,t,u,ht,_,ha,hm,hb,_,hh⟩ |
      ⟨_,_,_,t,u,ht,_,ha,hm,hb,_,hh⟩) <;>
      norm_num [L] at hm hb hh ha <;> omega
  have h53 : ¬ d2Literal458Hit2342 13 13 91 := by unfold d2Literal458Hit2342; decide +kernel
  have h54 : ¬ d2FirstPressureHit0005 13 13 91 := by unfold d2FirstPressureHit0005; decide +kernel
  have h55 : ¬ d2SixElevenHit0005 13 13 91 := by unfold d2SixElevenHit0005; decide +kernel
  have h56 : ¬ fixedBandHit0027 13 13 91 := by unfold fixedBandHit0027; decide +kernel
  have h57 : ¬ fixedG29Hit0203 13 13 91 := by unfold fixedG29Hit0203; decide +kernel
  have h58 : ¬ fixedD242566Hit0203 13 13 91 := by unfold fixedD242566Hit0203; decide +kernel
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
  refine ⟨?_,hcap _,h48⟩
  refine ⟨?_,hcap _,h47⟩
  refine ⟨?_,hcap _,h46⟩
  refine ⟨?_,hcap _,h45⟩
  refine ⟨?_,hcap _,h44⟩
  refine ⟨?_,hcap _,h43⟩
  refine ⟨?_,hcap _,h42⟩
  refine ⟨?_,hcap _,h41⟩
  refine ⟨?_,hcap _,h40⟩
  exact ⟨h0,hcap _,h39⟩

#print axioms band91_original_p37_live_1702
end RectangularH3.Backwards107
