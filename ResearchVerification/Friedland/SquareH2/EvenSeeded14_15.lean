import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_15

open EvenSeededReduced SquareWidthAnchors

theorem square_15 : BoundedSquare 14 15 := by
  apply bounded_of_plan 7 15 75 (by decide) (by decide) (by decide) plan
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

#print axioms square_15

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_15
