import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

open EvenSeededReduced SquareWidthAnchors

theorem square_146 : BoundedSquare 12 146 := by
  apply bounded_of_plan 6 146 847 (by decide) (by decide) (by decide) plan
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

#print axioms square_146

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
