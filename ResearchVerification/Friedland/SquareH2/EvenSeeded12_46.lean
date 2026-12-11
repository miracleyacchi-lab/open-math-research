import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_46

open EvenSeededReduced SquareWidthAnchors

theorem square_46 : BoundedSquare 12 46 := by
  apply bounded_of_plan 6 46 249 (by decide) (by decide) (by decide) plan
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

#print axioms square_46

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_46
