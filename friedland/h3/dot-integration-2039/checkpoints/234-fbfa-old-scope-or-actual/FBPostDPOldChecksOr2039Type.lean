import FBPostDPOldChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example {B : Scope} (cs : List (OldSoundChecker2039 B)) :
    ∀ x, oldChecksOr2039 cs x=true → ¬ExactRowGuard2039 B x :=
  oldChecksOr_sound2039 cs
#check @RectangularH3.DotFiniteNarrow2039.OldSoundChecker2039.sound
#check @RectangularH3.DotFiniteNarrow2039.oldChecksOr_sound2039
#print axioms RectangularH3.DotFiniteNarrow2039.oldChecksOr_sound2039
