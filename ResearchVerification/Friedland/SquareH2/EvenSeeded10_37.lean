import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_37

open EvenSeededReduced SquareWidthAnchors

theorem square_37 : BoundedSquare 10 37 := by
  apply bounded_of_plan 5 37 167 (by decide) (by decide) (by decide) plan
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

#print axioms square_37

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_37
