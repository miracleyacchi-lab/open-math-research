import FBFormerRidgeScanBridge2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example : FormerRidgeNumeric.twoTests = V24U2.twoTests := formerRidgeTwoTests_eq2039
example : ∀ l e c r j, FormerRidgeNumeric.scan705 l e c r j=true →
    Upper.Ridge.scan705 l e c r j=true := formerRidgeScan_sound2039
example : ∀ x, FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x=true →
    ¬ExactRowGuard2039 PostDPFA2039 x := formerRidgeAt1126_oldSoundA2039
example : ∀ x, FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x=true →
    ¬ExactRowGuard2039 PostDPFB2039 x := formerRidgeAt1126_oldSoundB2039

#check @RectangularH3.DotFiniteNarrow2039.formerRidgeTwoTests_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerRidgeScan_sound2039
#check @RectangularH3.DotFiniteNarrow2039.formerRidgeAt1126_oldSoundA2039
#check @RectangularH3.DotFiniteNarrow2039.formerRidgeAt1126_oldSoundB2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerRidgeTwoTests_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerRidgeScan_sound2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerRidgeAt1126_oldSoundA2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerRidgeAt1126_oldSoundB2039
