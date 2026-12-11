import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape6
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Rank6

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

open EvenSeededReduced SquareWidthAnchors

theorem square_23 : BoundedSquare 14 23 := by
  apply bounded_of_plan 7 23 128 (by decide) (by decide) (by decide) plan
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

#print axioms square_23

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23
