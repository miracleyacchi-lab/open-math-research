import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_34

open EvenSeededReduced SquareWidthAnchors

theorem square_34 : BoundedSquare 12 34 := by
  apply bounded_of_plan 6 34 178 (by decide) (by decide) (by decide) plan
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

#print axioms square_34

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_34
