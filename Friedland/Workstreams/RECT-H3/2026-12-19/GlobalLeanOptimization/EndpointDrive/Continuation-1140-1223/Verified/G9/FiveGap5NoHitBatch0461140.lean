import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_46_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬adaptiveBalancedQuotaHit2258 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold adaptiveBalancedQuotaHit2258; decide +kernel)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [adaptiveBalancedQuotaHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_46_1140

theorem five_gap5_nohit_47_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬secondActualHit2258 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
  · subst m
    first
    | (unfold secondActualHit2258; decide +kernel)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> intros <;> omega)
    | (norm_num [secondActualHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel),oddSecondActualHit2258,integerSecondActualHit2258] <;> done)
#print axioms five_gap5_nohit_47_1140

theorem five_gap5_nohit_48_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬remainderActualHit2258 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold remainderActualHit2258; decide +kernel)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [remainderActualHit2258,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_48_1140

theorem five_gap5_nohit_49_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬smallSecondActualHit2320 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold smallSecondActualHit2320; decide +kernel)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [smallSecondActualHit2320,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_49_1140

theorem five_gap5_nohit_50_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬oddPencilActualHit2320 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    change ¬oddPencilActualHit2320 5 20 25
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 20 25=53 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 22 27
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 22 27=58 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 24 29
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 24 29=63 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 26 31
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 26 31=68 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 30 35
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 30 35=78 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 32 37
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 32 37=83 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 36 41
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 36 41=93 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬oddPencilActualHit2320 5 42 47
    unfold oddPencilActualHit2320 OddGate2320
    simp only [show expected 5 42 47=108 by decide +kernel]
    rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩|⟨_,_,t,u,ht,he,ha,hm,hB,hu,hrank⟩) <;> norm_num [L] at * <;> omega
#print axioms five_gap5_nohit_50_1140

end RectangularH3.Backwards107
