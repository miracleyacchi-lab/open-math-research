import FBFAFormerOldPrefix2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example : List (OldSoundChecker2039 PostDPFA2039) := formerOldPrefixA2039
example : List (OldSoundChecker2039 PostDPFB2039) := formerOldPrefixB2039

example (more : List (OldSoundChecker2039 PostDPFA2039)) :
    ∀ x, formerOldCheckA2039 more x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  formerOldCheckA_sound2039 more

example (more : List (OldSoundChecker2039 PostDPFB2039)) :
    ∀ x, formerOldCheckB2039 more x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  formerOldCheckB_sound2039 more

#check @RectangularH3.DotFiniteNarrow2039.formerOldPrefixA2039
#check @RectangularH3.DotFiniteNarrow2039.formerOldPrefixB2039
#check @RectangularH3.DotFiniteNarrow2039.formerOldCheckA_sound2039
#check @RectangularH3.DotFiniteNarrow2039.formerOldCheckB_sound2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerOldCheckA_sound2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerOldCheckB_sound2039
