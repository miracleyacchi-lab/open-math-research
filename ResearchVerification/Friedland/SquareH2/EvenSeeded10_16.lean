import ResearchVerification.Friedland.SquareH2.EvenReducedUnits
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16

open EvenSeededReduced SquareWidthAnchors

theorem square_16 : BoundedSquare 10 16 := by
  apply EvenReducedUnits.bounded_of_units 5 16 64 (by decide) (by decide) (by decide) (layout plan) data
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

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
