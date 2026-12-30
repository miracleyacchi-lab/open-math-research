import FBFormerBankBridge2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example : ∀ x, FormerBankNumeric.acceptsVRow2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  formerAcceptsV_oldSoundA2039
example : ∀ x, FormerBankNumeric.acceptsVRow2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  formerAcceptsV_oldSoundB2039
example (scan : Nat → Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ l e c r j, scan l e c r j=true → Upper.Ridge.scan705 l e c r j=true) :
    ∀ x, FormerBankNumeric.at1126Row2039 scan x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  formerAt1126_oldSoundA2039 scan sound
example (scan : Nat → Nat → Nat → Nat → Nat → Bool)
    (sound : ∀ l e c r j, scan l e c r j=true → Upper.Ridge.scan705 l e c r j=true) :
    ∀ x, FormerBankNumeric.at1126Row2039 scan x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  formerAt1126_oldSoundB2039 scan sound

#check @RectangularH3.DotFiniteNarrow2039.formerAfter_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerR101_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerB101_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerCheck101_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerCheck103_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerExpectedHigh_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerAcceptsV_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerAcceptsV_done11612039
#check @RectangularH3.DotFiniteNarrow2039.formerAcceptsV_oldSoundA2039
#check @RectangularH3.DotFiniteNarrow2039.formerAcceptsV_oldSoundB2039
#check @RectangularH3.DotFiniteNarrow2039.formerAt1126_hit2039
#check @RectangularH3.DotFiniteNarrow2039.formerAt1126_paid11272039
#check @RectangularH3.DotFiniteNarrow2039.postFA_paid1127_excludes2039
#check @RectangularH3.DotFiniteNarrow2039.postFB_paid1127_excludes2039
#check @RectangularH3.DotFiniteNarrow2039.formerAt1126_oldSoundA2039
#check @RectangularH3.DotFiniteNarrow2039.formerAt1126_oldSoundB2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAfter_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerR101_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerB101_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCheck101_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCheck103_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerExpectedHigh_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAcceptsV_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAcceptsV_done11612039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAcceptsV_oldSoundA2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAcceptsV_oldSoundB2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAt1126_hit2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAt1126_paid11272039
#print axioms RectangularH3.DotFiniteNarrow2039.postFA_paid1127_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFB_paid1127_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAt1126_oldSoundA2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerAt1126_oldSoundB2039
