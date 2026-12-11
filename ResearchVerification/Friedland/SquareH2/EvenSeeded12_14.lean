import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_14

open EvenSeededReduced SquareWidthAnchors

theorem square_14 : BoundedSquare 12 14 := by
  apply bounded_of_plan 6 14 62 (by decide) (by decide) (by decide) plan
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

#print axioms square_14

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
