import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_24

open EvenSeededReduced SquareWidthAnchors

theorem square_24 : BoundedSquare 10 24 := by
  apply bounded_of_plan 5 24 103 (by decide) (by decide) (by decide) plan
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

#print axioms square_24

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_24
