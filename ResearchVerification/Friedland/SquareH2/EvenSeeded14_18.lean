import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_18

open EvenSeededReduced SquareWidthAnchors

theorem square_18 : BoundedSquare 14 18 := by
  apply bounded_of_plan 7 18 95 (by decide) (by decide) (by decide) plan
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

#print axioms square_18

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_18
