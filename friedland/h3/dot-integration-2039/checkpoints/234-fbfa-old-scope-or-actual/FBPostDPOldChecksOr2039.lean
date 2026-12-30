import FinitePostDPEnumeration2039

/-! SOURCE-ONLY compositional positive former-guard checker.
    Every list item carries its own actual guard-exclusion theorem.
    A candidate or arithmetic result cannot fill the proof field;
    if no checker passes, row is unresolved, not excluded. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

structure OldSoundChecker2039 (B : Scope) where
  check : RankRow2039 → Bool
  sound : ∀ x, check x=true → ¬ExactRowGuard2039 B x

def oldChecksOr2039 {B : Scope} (cs : List (OldSoundChecker2039 B))
    (x : RankRow2039) : Bool :=
  cs.any fun checker => checker.check x

theorem oldChecksOr_sound2039 {B : Scope} (cs : List (OldSoundChecker2039 B)) :
    ∀ x, oldChecksOr2039 cs x=true → ¬ExactRowGuard2039 B x := by
  intro x hit
  unfold oldChecksOr2039 at hit
  obtain ⟨checker,_,h⟩ := List.any_eq_true.mp hit
  exact checker.sound x h

#print axioms oldChecksOr_sound2039
end RectangularH3.DotFiniteNarrow2039
