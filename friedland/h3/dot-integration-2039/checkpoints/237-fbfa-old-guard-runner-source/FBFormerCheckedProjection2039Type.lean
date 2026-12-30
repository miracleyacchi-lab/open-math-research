import FBFormerCheckedProjection2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example {x : RankRow2039} (h : FormerCheckedHit2039 x) :
    ¬ExactRowGuard2039 PostDPFA2039 x :=
  postFA_checkedHit_excludes2039 h
example {x : RankRow2039} (h : FormerCheckedHit2039 x) :
    ¬ExactRowGuard2039 PostDPFB2039 x :=
  postFB_checkedHit_excludes2039 h

#check @RectangularH3.DotFiniteNarrow2039.originalBatchA_no_checkedHit2039
#check @RectangularH3.DotFiniteNarrow2039.originalBatchB_no_checkedHit2039
#check @RectangularH3.DotFiniteNarrow2039.postFA_checkedHit_excludes2039
#check @RectangularH3.DotFiniteNarrow2039.postFB_checkedHit_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.originalBatchA_no_checkedHit2039
#print axioms RectangularH3.DotFiniteNarrow2039.originalBatchB_no_checkedHit2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFA_checkedHit_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFB_checkedHit_excludes2039
