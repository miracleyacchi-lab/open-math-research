import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_5_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdG9PureHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdG9PureHitNext; decide +kernel)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdG9PureHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_5_1140

theorem five_gap5_nohit_6_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdArchiveBinaryHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveBinaryHitNext; decide +kernel)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveBinaryHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_6_1140

theorem five_gap5_nohit_7_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWideNonFourHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWideNonFourHitNext; decide +kernel)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWideNonFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_7_1140

theorem five_gap5_nohit_8_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdDirectFourHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdDirectFourHitNext; decide +kernel)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdDirectFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_8_1140

theorem five_gap5_nohit_9_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdAllFourHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdAllFourHitNext; decide +kernel)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdAllFourHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_9_1140

end RectangularH3.Backwards107
