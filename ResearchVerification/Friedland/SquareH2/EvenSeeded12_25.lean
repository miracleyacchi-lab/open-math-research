import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_25

open EvenSeededReduced SquareWidthAnchors

theorem square_25 : BoundedSquare 12 25 := by
  apply bounded_of_plan 6 25 125 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5

#print axioms square_25

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
