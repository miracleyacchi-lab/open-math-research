import Five812CutP380853
import FourS1OldLate0933
import FourS1P27From0933
import FourS1NoGrouped0933
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
namespace RectangularH3.Backwards107

/-- One genuine pre-cut P39 endpoint, not merely an arithmetic candidate. -/
theorem four_10_24_p39_live0933 :
    Strict 4 10 24 ∧ scopeAfterFive8120853 4 10 24 ∧
      Cap scopeAfterFive8120853 4 10 24 ∧
      expected 4 10 24=27 ∧ deficit 4 10 24=L 4 10+1 := by
  obtain ⟨hs,h27,hc27⟩ := four_10_24_p27_from_p37_0933 four_10_24_old_late0933
  have hG := four_10_24_no_grouped0933
  have hA : ¬activePermutationHit0338 4 10 24 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 4 10 24 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hcap (P : Scope) : Cap P 4 10 24 := fun _ _ => by decide +kernel
  have h28 : scopeAfterCyclicShift0338 4 10 24 := ⟨h27,hc27,hCy⟩
  have h29 : scopeAfterActiveShift0338 4 10 24 := ⟨h28,hcap _,hA⟩
  have h30 : scopeAfterGroupedShift0411 4 10 24 := ⟨h29,hcap _,hG⟩
  have hn31 : ¬fiveBottomOddHit0411 4 10 24 := by rintro ⟨m,_,_,_,_⟩; omega
  have h31 : scopeAfterOddFiveBottom0411 4 10 24 := ⟨h30,hcap _,hn31⟩
  have hn32 : ¬fiveBottomEvenHit0411 4 10 24 := by rintro ⟨m,_,_,_,_⟩; omega
  have h32 : scopeAfterEvenFiveBottom0450 4 10 24 := ⟨h31,hcap _,hn32⟩
  have hn33 : ¬fiveGapTwoOddHit0534 4 10 24 := by rintro ⟨m,_,_,_,_⟩; omega
  have h33 : scopeAfterGapTwoOdd0534 4 10 24 := ⟨h32,hcap _,hn33⟩
  have hn34 : ¬thirdG9FullRankTopHit0615 4 10 24 := by rintro ⟨_,_,t,h6,ha,_,_⟩; omega
  have h34 : scopeAfterG9FullRankTop0615 4 10 24 := ⟨h33,hcap _,hn34⟩
  have hn35 : ¬fiveGapTwoEvenHit0615 4 10 24 := by rintro ⟨m,_,_,_,_⟩; omega
  have h35 : scopeAfterGapTwoEven0615 4 10 24 := ⟨h34,hcap _,hn35⟩
  have hn36 : ¬seven7717Hit0711 4 10 24 := by unfold seven7717Hit0711; omega
  have h36 : scopeAfterSeven77170711 4 10 24 := ⟨h35,hcap _,hn36⟩
  have hn37 : ¬five1014Hit0812 4 10 24 := by unfold five1014Hit0812; omega
  have h37 : scopeAfterFive10140812 4 10 24 := ⟨h36,hcap _,hn37⟩
  have hn38 : ¬five1216Hit0853 4 10 24 := by unfold five1216Hit0853; omega
  have h38 : scopeAfterFive12160853 4 10 24 := ⟨h37,hcap _,hn38⟩
  have hn39 : ¬five812Hit0853 4 10 24 := by unfold five812Hit0853; omega
  exact ⟨hs,⟨h38,hcap _,hn39⟩,hcap _,by decide +kernel,by decide +kernel⟩

#print axioms four_10_24_p39_live0933
end RectangularH3.Backwards107
