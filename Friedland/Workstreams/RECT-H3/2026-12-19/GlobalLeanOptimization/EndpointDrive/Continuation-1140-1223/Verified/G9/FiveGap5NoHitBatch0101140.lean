import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_10_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdArchiveOutsideHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdArchiveOutsideHitNext; decide +kernel)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdArchiveOutsideHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_10_1140

theorem five_gap5_nohit_11_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬archiveWingConstructiveHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold archiveWingConstructiveHitNext; decide +kernel)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [archiveWingConstructiveHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_11_1140

theorem five_gap5_nohit_12_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingG9PureHit2305 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingG9PureHit2305; decide +kernel)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingG9PureHit2305,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_12_1140

theorem five_gap5_nohit_13_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingThinA14FirstHit2329 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14FirstHit2329; decide +kernel)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14FirstHit2329,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_13_1140

theorem five_gap5_nohit_14_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingThinA14SecondHit2348 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingThinA14SecondHit2348; decide +kernel)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingThinA14SecondHit2348,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_14_1140

end RectangularH3.Backwards107
