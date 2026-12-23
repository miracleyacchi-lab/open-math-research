import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_51_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬mixedPencilActualHit2342 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    change ¬mixedPencilActualHit2342 5 20 25
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 20 25=53 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 22 27
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 22 27=58 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 24 29
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 24 29=63 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 26 31
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 26 31=68 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 30 35
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 30 35=78 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 32 37
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 32 37=83 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 36 41
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 36 41=93 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
  · subst m
    change ¬mixedPencilActualHit2342 5 42 47
    unfold mixedPencilActualHit2342 MixedThreeGate2342
    simp only [show expected 5 42 47=108 by decide +kernel]
    rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩|⟨_,_,_,t,u,ht,he,ha,hm,hB,hU,hrank⟩) <;> norm_num [L] at * <;> omega
#print axioms five_gap5_nohit_51_1140

theorem five_gap5_nohit_52_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬d2Literal458Hit2342 5 (2*m) (2*m+5) := by
  unfold d2Literal458Hit2342
  intro h
  exact (by decide : (5:Nat)≠4) (congrArg Prod.fst h)
#print axioms five_gap5_nohit_52_1140

theorem five_gap5_nohit_53_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬d2FirstPressureHit0005 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2FirstPressureHit0005; decide +kernel)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2FirstPressureHit0005,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_53_1140

theorem five_gap5_nohit_54_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬d2SixElevenHit0005 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold d2SixElevenHit0005; decide +kernel)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [d2SixElevenHit0005,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_54_1140

theorem five_gap5_nohit_55_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬fixedBandHit0027 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold fixedBandHit0027; decide +kernel)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [fixedBandHit0027,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_55_1140

end RectangularH3.Backwards107
