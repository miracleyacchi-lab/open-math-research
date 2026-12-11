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

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17

open EvenSeededReduced SquareWidthAnchors

theorem square_17 : BoundedSquare 10 17 := by
  apply bounded_of_plan 5 17 69 (by decide) (by decide) (by decide) plan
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
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4

#print axioms square_17

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
