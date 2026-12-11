import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33Rank3

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_33

open EvenSeededReduced SquareWidthAnchors

theorem square_33 : BoundedSquare 8 33 := by
  apply bounded_of_plan 4 33 121 (by decide) (by decide) (by decide) plan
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

#print axioms square_33

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_33
