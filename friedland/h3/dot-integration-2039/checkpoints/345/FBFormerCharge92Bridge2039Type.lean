import FBFormerCharge92Bridge2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example : FormerCharge92Numeric.Levels = Cells92.Layout92.Levels := formerCharge92Levels_eq2039
example : FormerCharge92Numeric.Gate92 = Cells92.Layout92.Gate92 := formerCharge92Gate_eq2039
example (x : RankRow2039) (h : FormerCharge92Numeric.hit2039 x=true) :
    Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := formerCharge92_accepts2039 x h
example : ∀ x, FormerCharge92Numeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  formerCharge92_oldSoundA2039
example : ∀ x, FormerCharge92Numeric.hit2039 x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  formerCharge92_oldSoundB2039

#check @RectangularH3.DotFiniteNarrow2039.formerCharge92Levels_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerCharge92Gate_eq2039
#check @RectangularH3.DotFiniteNarrow2039.formerCharge92_accepts2039
#check @RectangularH3.DotFiniteNarrow2039.formerCharge92_oldSoundA2039
#check @RectangularH3.DotFiniteNarrow2039.formerCharge92_oldSoundB2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCharge92Levels_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCharge92Gate_eq2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCharge92_accepts2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCharge92_oldSoundA2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerCharge92_oldSoundB2039
