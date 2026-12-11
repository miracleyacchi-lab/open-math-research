import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_17

open EvenSeededReduced SquareWidthAnchors

theorem square_17 : BoundedSquare 14 17 := by
  apply bounded_of_plan 7 17 88 (by decide) (by decide) (by decide) plan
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

#print axioms square_17

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_17
