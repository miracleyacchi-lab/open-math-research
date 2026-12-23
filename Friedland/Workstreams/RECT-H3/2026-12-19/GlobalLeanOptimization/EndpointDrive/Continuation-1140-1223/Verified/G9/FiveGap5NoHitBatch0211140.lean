import P47RankTopScope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem five_gap5_nohit_21_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬allBoundaryMatchingHit0702 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
  · subst m
    first
    | (unfold allBoundaryMatchingHit0702; decide +kernel)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> intros <;> omega)
    | (norm_num [allBoundaryMatchingHit0702,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel),Boundary.Matching.Covers,Boundary.Matching.Gate,Boundary.Matching.maxOwners] <;> done)
#print axioms five_gap5_nohit_21_1140

theorem five_gap5_nohit_22_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingA16FirstHit0718 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FirstHit0718; decide +kernel)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FirstHit0718,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_22_1140

theorem five_gap5_nohit_23_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingA16SecondHit0734 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16SecondHit0734; decide +kernel)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16SecondHit0734,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_23_1140

theorem five_gap5_nohit_24_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingA16ThirdHit0749 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16ThirdHit0749; decide +kernel)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16ThirdHit0749,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_24_1140

theorem five_gap5_nohit_25_1140 {m : ℕ} (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) : ¬thirdWingA16FourthHit0808 5 (2*m) (2*m+5) := by
  rcases hm with h|h|h|h|h|h|h|h
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 20 25=53 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 22 27=58 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 24 29=63 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 26 31=68 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 30 35=78 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 32 37=83 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 36 41=93 by decide +kernel)] <;> done)
  · subst m
    first
    | (unfold thirdWingA16FourthHit0808; decide +kernel)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> intros <;> omega)
    | (norm_num [thirdWingA16FourthHit0808,deficit,L,Upper,(show expected 5 42 47=108 by decide +kernel)] <;> done)
#print axioms five_gap5_nohit_25_1140

end RectangularH3.Backwards107
