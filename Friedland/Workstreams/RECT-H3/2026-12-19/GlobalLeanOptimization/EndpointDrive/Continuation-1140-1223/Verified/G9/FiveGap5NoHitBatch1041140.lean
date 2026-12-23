import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_104_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬fourFirstExcessShortHit1015 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fourFirstExcessShortHit1015; decide +kernel)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fourFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_104_1140

theorem five_gap5_nohit_105_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬generalFirstExcessHit1015 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessHit1015; decide +kernel)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_105_1140

theorem five_gap5_nohit_106_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬generalFirstExcessShortHit1015 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessShortHit1015; decide +kernel)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessShortHit1015,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_106_1140

theorem five_gap5_nohit_107_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬generalFirstExcessAllHit1059 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold generalFirstExcessAllHit1059; decide +kernel)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [generalFirstExcessAllHit1059,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_107_1140

end RectangularH3.Backwards107
