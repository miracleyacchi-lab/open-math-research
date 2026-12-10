import ResearchVerification.Friedland.SquareH2.SmallOddHeadCoreDispatch
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70

/-! The remaining two special original proof constructions. -/
namespace ResearchVerification.Friedland.SquareH2.SmallOddFinalTwo
open SquareWidthAnchors

theorem exact_of_last_two (h921 : BoundedSquare 9 21)
    (h13258 : BoundedSquare 13 258) : H2AnchorEquivalence.H2Exact :=
  SmallOddHeadCoreDispatch.exact_of_last_three h921 HeadCoreAnchor9_70.square h13258

#print axioms exact_of_last_two
end ResearchVerification.Friedland.SquareH2.SmallOddFinalTwo
