import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_71

open EvenSeededReduced SquareWidthAnchors

theorem square_71 : BoundedSquare 12 71 := by
  apply bounded_of_plan 6 71 398 (by decide) (by decide) (by decide) plan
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

#print axioms square_71

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_71
