import ResearchVerification.Friedland.SquareH2.EvenReducedUnits
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10

open EvenSeededReduced SquareWidthAnchors

theorem square_10 : BoundedSquare 10 10 := by
  apply EvenReducedUnits.bounded_of_units 5 10 36 (by decide) (by decide) (by decide) (layout plan) data
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
  · intro i
    fin_cases i
    · exact Part0.unit
    · exact Part1.unit
    · exact Part2.unit
    · exact Part3.unit
    · exact Part4.unit

#print axioms square_10

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10
