import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34Rank3

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_34

open EvenSeededReduced SquareWidthAnchors

theorem square_34 : BoundedSquare 8 34 := by
  apply bounded_of_plan 4 34 125 (by decide) (by decide) (by decide) plan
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
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3

#print axioms square_34

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_34
