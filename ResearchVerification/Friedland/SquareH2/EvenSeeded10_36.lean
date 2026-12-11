import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_36

open EvenSeededReduced SquareWidthAnchors

theorem square_36 : BoundedSquare 10 36 := by
  apply bounded_of_plan 5 36 162 (by decide) (by decide) (by decide) plan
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

#print axioms square_36

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_36
