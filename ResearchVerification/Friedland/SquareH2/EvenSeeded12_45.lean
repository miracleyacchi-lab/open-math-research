import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_45

open EvenSeededReduced SquareWidthAnchors

theorem square_45 : BoundedSquare 12 45 := by
  apply bounded_of_plan 6 45 243 (by decide) (by decide) (by decide) plan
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

#print axioms square_45

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_45
