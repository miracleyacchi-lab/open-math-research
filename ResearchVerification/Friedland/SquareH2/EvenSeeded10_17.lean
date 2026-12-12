import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank4

import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17

open EvenSeededReduced SquareWidthAnchors

theorem square_17 : BoundedSquare 10 17 := by
  apply EvenReducedUnits.bounded_of_units 5 17 69 (by decide) (by decide) (by decide) literalLayout literalData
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

#print axioms square_17

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
