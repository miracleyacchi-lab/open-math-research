import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16Rank3

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_16

open EvenSeededReduced SquareWidthAnchors

theorem square_16 : BoundedSquare 8 16 := by
  apply bounded_of_plan 4 16 54 (by decide) (by decide) (by decide) plan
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

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_16
