import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_20

open EvenSeededReduced SquareWidthAnchors

theorem square_20 : BoundedSquare 14 20 := by
  apply bounded_of_plan 7 20 108 (by decide) (by decide) (by decide) plan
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

#print axioms square_20

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_20
