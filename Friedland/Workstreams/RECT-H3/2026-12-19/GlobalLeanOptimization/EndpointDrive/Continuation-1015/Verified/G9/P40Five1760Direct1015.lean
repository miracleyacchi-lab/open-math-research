import FourS1CutP390933
import P30Five1760Actual1015
namespace RectangularH3.Backwards107
theorem five_17_60_p40_direct1015 :
 Strict 5 17 60 ∧ expected 5 17 60=64 ∧
 60=smallRankHigh0225 5 17 64 ∧ scopeAfterFourFirstExcess0933 5 17 60 ∧
 Cap scopeAfterFourFirstExcess0933 5 17 60 := by
 obtain ⟨hs,hr,ht,hp30,hc30⟩ := five_17_60_p30_actual1015
 have hn31 : ¬fiveBottomOddHit0411 5 17 60 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp31 : scopeAfterOddFiveBottom0411 5 17 60 := ⟨hp30,hc30,hn31⟩
 have hc31 : Cap scopeAfterOddFiveBottom0411 5 17 60 := fun u hn=>hc30 u hn.1
 have hn32 : ¬fiveBottomEvenHit0411 5 17 60 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp32 : scopeAfterEvenFiveBottom0450 5 17 60 := ⟨hp31,hc31,hn32⟩
 have hc32 : Cap scopeAfterEvenFiveBottom0450 5 17 60 := fun u hn=>hc31 u hn.1
 have hn33 : ¬fiveGapTwoOddHit0534 5 17 60 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp33 : scopeAfterGapTwoOdd0534 5 17 60 := ⟨hp32,hc32,hn33⟩
 have hc33 : Cap scopeAfterGapTwoOdd0534 5 17 60 := fun u hn=>hc32 u hn.1
 have hn34 : ¬thirdG9FullRankTopHit0615 5 17 60 := by rintro ⟨_,_,t,h6,ha,_,_⟩; omega
 have hp34 : scopeAfterG9FullRankTop0615 5 17 60 := ⟨hp33,hc33,hn34⟩
 have hc34 : Cap scopeAfterG9FullRankTop0615 5 17 60 := fun u hn=>hc33 u hn.1
 have hn35 : ¬fiveGapTwoEvenHit0615 5 17 60 := by rintro ⟨m,_,_,hb,hc⟩; omega
 have hp35 : scopeAfterGapTwoEven0615 5 17 60 := ⟨hp34,hc34,hn35⟩
 have hc35 : Cap scopeAfterGapTwoEven0615 5 17 60 := fun u hn=>hc34 u hn.1
 have hn36 : ¬seven7717Hit0711 5 17 60 := by unfold seven7717Hit0711; omega
 have hp36 : scopeAfterSeven77170711 5 17 60 := ⟨hp35,hc35,hn36⟩
 have hc36 : Cap scopeAfterSeven77170711 5 17 60 := fun u hn=>hc35 u hn.1
 have hn37 : ¬five1014Hit0812 5 17 60 := by unfold five1014Hit0812; omega
 have hp37 : scopeAfterFive10140812 5 17 60 := ⟨hp36,hc36,hn37⟩
 have hc37 : Cap scopeAfterFive10140812 5 17 60 := fun u hn=>hc36 u hn.1
 have hn38 : ¬five1216Hit0853 5 17 60 := by unfold five1216Hit0853; omega
 have hp38 : scopeAfterFive12160853 5 17 60 := ⟨hp37,hc37,hn38⟩
 have hc38 : Cap scopeAfterFive12160853 5 17 60 := fun u hn=>hc37 u hn.1
 have hn39 : ¬five812Hit0853 5 17 60 := by unfold five812Hit0853; omega
 have hp39 : scopeAfterFive8120853 5 17 60 := ⟨hp38,hc38,hn39⟩
 have hc39 : Cap scopeAfterFive8120853 5 17 60 := fun u hn=>hc38 u hn.1
 have hn40 : ¬fourFirstExcessHit0933 5 17 60 := by unfold fourFirstExcessHit0933; simp
 have hp40 : scopeAfterFourFirstExcess0933 5 17 60 := ⟨hp39,hc39,hn40⟩
 have hc40 : Cap scopeAfterFourFirstExcess0933 5 17 60 := fun u hn=>hc39 u hn.1
 exact ⟨hs,hr,ht,hp40,hc40⟩
#print axioms five_17_60_p40_direct1015
end RectangularH3.Backwards107
