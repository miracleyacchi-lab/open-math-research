import FBPostDPOldScopeProjection2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example {B : Scope} {x : RankRow2039}
    (g : ExactRowGuard2039 B x) :
    CurrentP71.hard x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r :=
  exactRow_hard2039 g

example {B : Scope} {x : RankRow2039}
    (g : ExactRowGuard2039 B x) :
    W193 x.a x.b (smallRankHigh0225 x.a x.b x.r) :=
  exactRow_W1932039 g

example {B : Scope} {x : RankRow2039}
    (h : ¬CurrentP71.hard x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r) :
    ¬ExactRowGuard2039 B x := originalNotHard_excludes2039 h

example {P : Scope} {a b r : Nat} (g : Unified93.boxes P a b r) :
    P a b r ∧
    ¬Flow66.passes a b (smallRankHigh0225 a b r) r ∧
    ¬Charge90.passes a b (smallRankHigh0225 a b r) r ∧
    ¬Charge92.accepts a b (smallRankHigh0225 a b r) r :=
  boxes_originalGuards2039 g

example {x : RankRow2039} (g : ExactRowGuard2039 PostDPFA2039 x) :
    Batch64.boxA x.a x.b x.r ∧
    ¬Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r :=
  postFA_originalGuards2039 g

example {x : RankRow2039} (g : ExactRowGuard2039 PostDPFB2039 x) :
    Batch64.boxB x.a x.b x.r ∧
    ¬Flow66.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge90.passes x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge92.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r ∧
    ¬Charge101.accepts x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r :=
  postFB_originalGuards2039 g

#check @RectangularH3.DotFiniteNarrow2039.postFA_oldScalarPositive_excludes2039
#check @RectangularH3.DotFiniteNarrow2039.postFB_oldScalarPositive_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.exactRow_hard2039
#print axioms RectangularH3.DotFiniteNarrow2039.exactRow_W1932039
#print axioms RectangularH3.DotFiniteNarrow2039.originalNotHard_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.boxes_originalGuards2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFA_originalGuards2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFB_originalGuards2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFA_oldScalarPositive_excludes2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFB_oldScalarPositive_excludes2039
