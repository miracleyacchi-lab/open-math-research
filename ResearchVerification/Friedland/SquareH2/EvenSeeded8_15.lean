import ResearchVerification.Friedland.SquareH2.EvenReducedUnits
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Rank3

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_15

open EvenSeededReduced SquareWidthAnchors

theorem square_15 : BoundedSquare 8 15 := by
  apply EvenReducedUnits.bounded_of_units 4 15 50 (by decide) (by decide) (by decide) (layout plan) data
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
  · intro i
    fin_cases i
    · exact Part0.unit
    · exact Part1.unit
    · exact Part2.unit
    · exact Part3.unit

#print axioms square_15

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_15
