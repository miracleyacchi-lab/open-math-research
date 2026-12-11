import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_16

open EvenSeededReduced SquareWidthAnchors

theorem square_16 : BoundedSquare 14 16 := by
  apply bounded_of_plan 7 16 82 (by decide) (by decide) (by decide) plan
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
    · exact normalized6
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
    · exact covers6
  · intro i
    fin_cases i
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_16
