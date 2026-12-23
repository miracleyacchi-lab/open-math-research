import FourS1CutP390933
import FourS1ShortOldLate1015
import FourS1ShortP27From1015
import FourS1ShortNoGrouped1015
import ActiveIntoGrouped0534
import ActiveCyclicInclusion0338
namespace RectangularH3.Backwards107

/-- One genuine pre-cut P40 endpoint, not merely an arithmetic candidate. -/
theorem four_6_13_p40_live1015 :
    Strict 4 6 13 ∧ scopeAfterFourFirstExcess0933 4 6 13 ∧
      Cap scopeAfterFourFirstExcess0933 4 6 13 ∧
      expected 4 6 13=15 ∧ deficit 4 6 13=L 4 6+1 := by
  obtain ⟨hs,h27,hc27⟩ := four_6_13_p27_from_p37_1015 four_6_13_old_late1015
  have hG := four_6_13_no_grouped1015
  have hA : ¬activePermutationHit0338 4 6 13 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 4 6 13 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have hcap (P : Scope) : Cap P 4 6 13 := fun _ _ => by decide +kernel
  have h28 : scopeAfterCyclicShift0338 4 6 13 := ⟨h27,hc27,hCy⟩
  have h29 : scopeAfterActiveShift0338 4 6 13 := ⟨h28,hcap _,hA⟩
  have h30 : scopeAfterGroupedShift0411 4 6 13 := ⟨h29,hcap _,hG⟩
  have hn31 : ¬fiveBottomOddHit0411 4 6 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h31 : scopeAfterOddFiveBottom0411 4 6 13 := ⟨h30,hcap _,hn31⟩
  have hn32 : ¬fiveBottomEvenHit0411 4 6 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h32 : scopeAfterEvenFiveBottom0450 4 6 13 := ⟨h31,hcap _,hn32⟩
  have hn33 : ¬fiveGapTwoOddHit0534 4 6 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h33 : scopeAfterGapTwoOdd0534 4 6 13 := ⟨h32,hcap _,hn33⟩
  have hn34 : ¬thirdG9FullRankTopHit0615 4 6 13 := by rintro ⟨_,_,t,h6,ha,_,_⟩; omega
  have h34 : scopeAfterG9FullRankTop0615 4 6 13 := ⟨h33,hcap _,hn34⟩
  have hn35 : ¬fiveGapTwoEvenHit0615 4 6 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h35 : scopeAfterGapTwoEven0615 4 6 13 := ⟨h34,hcap _,hn35⟩
  have hn36 : ¬seven7717Hit0711 4 6 13 := by unfold seven7717Hit0711; omega
  have h36 : scopeAfterSeven77170711 4 6 13 := ⟨h35,hcap _,hn36⟩
  have hn37 : ¬five1014Hit0812 4 6 13 := by unfold five1014Hit0812; omega
  have h37 : scopeAfterFive10140812 4 6 13 := ⟨h36,hcap _,hn37⟩
  have hn38 : ¬five1216Hit0853 4 6 13 := by unfold five1216Hit0853; omega
  have h38 : scopeAfterFive12160853 4 6 13 := ⟨h37,hcap _,hn38⟩
  have hn39 : ¬five812Hit0853 4 6 13 := by unfold five812Hit0853; omega
  have h39 : scopeAfterFive8120853 4 6 13 := ⟨h38,hcap _,hn39⟩
  have hn40 : ¬fourFirstExcessHit0933 4 6 13 := by unfold fourFirstExcessHit0933; omega
  exact ⟨hs,⟨h39,hcap _,hn40⟩,hcap _,by decide +kernel,by decide +kernel⟩

#print axioms four_6_13_p40_live1015
end RectangularH3.Backwards107
