import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_76

open EvenSeededReduced SquareWidthAnchors

theorem square_76 : BoundedSquare 10 76 := by
  apply bounded_of_plan 5 76 361 (by decide) (by decide) (by decide) plan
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

#print axioms square_76

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_76
