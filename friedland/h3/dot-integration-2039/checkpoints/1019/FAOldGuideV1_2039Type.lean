import FAOldGuideV1_2039
open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
example (x : RankRow2039) (p : FAOldGuide2039)
    (h : faOldGuideCheck2039 x p=true) :
    ¬ExactRowGuard2039 PostDPFA2039 x :=
  faOldGuideCheckSound2039 x p h
#check @faOldGuideCheck2039
#check @faOldGuideCheckSound2039
#check @faOldGuideHit_sound2039
#check @faOldGuideNoPaid_sound2039
#check @faOldGuideBand2039
#print axioms faOldGuideCheckSound2039
#print axioms faOldGuideHit_sound2039
#print axioms faOldGuideNoPaid_sound2039
#print axioms faOldGuideBand2039
