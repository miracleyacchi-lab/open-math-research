import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_0_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬finiteNegative387HitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold finiteNegative387HitNext; decide +kernel)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [finiteNegative387HitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_0_1140

theorem five_gap5_nohit_1_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdMatchingResidueHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdMatchingResidueHitNext; decide +kernel)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdMatchingResidueHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_1_1140

theorem five_gap5_nohit_2_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdPencilHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdPencilHitNext; decide +kernel)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdPencilHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_2_1140

theorem five_gap5_nohit_3_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdSpareOwnerHitNext 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdSpareOwnerHitNext; decide +kernel)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdSpareOwnerHitNext,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_3_1140

theorem five_gap5_nohit_4_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬sixOneActualHit 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold sixOneActualHit; decide +kernel)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [sixOneActualHit,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_4_1140

end RectangularH3.Backwards107
