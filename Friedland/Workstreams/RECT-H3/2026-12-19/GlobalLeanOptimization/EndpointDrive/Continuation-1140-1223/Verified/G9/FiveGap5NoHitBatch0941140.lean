import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_94_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬fiveBottomEvenHit0411 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveBottomEvenHit0411; decide +kernel)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveBottomEvenHit0411,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_94_1140

theorem five_gap5_nohit_95_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬fiveGapTwoOddHit0534 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoOddHit0534; decide +kernel)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoOddHit0534,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_95_1140

theorem five_gap5_nohit_96_1140 {m : ℕ} (_hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdG9FullRankTopHit0615 5 (2*m) (2*m+5) := by
  rintro ⟨_,_,t,h6,ha,_,_⟩
  omega
#print axioms five_gap5_nohit_96_1140
theorem five_gap5_nohit_97_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬fiveGapTwoEvenHit0615 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fiveGapTwoEvenHit0615; decide +kernel)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fiveGapTwoEvenHit0615,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_97_1140

theorem five_gap5_nohit_98_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬seven7717Hit0711 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold seven7717Hit0711; decide +kernel)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [seven7717Hit0711,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_98_1140

end RectangularH3.Backwards107
