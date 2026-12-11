import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_26

open EvenSeededReduced SquareWidthAnchors

theorem square_26 : BoundedSquare 12 26 := by
  apply bounded_of_plan 6 26 131 (by decide) (by decide) (by decide) plan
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

#print axioms square_26

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_26
