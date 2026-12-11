import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

open EvenSeededReduced SquareWidthAnchors

theorem square_145 : BoundedSquare 12 145 := by
  apply bounded_of_plan 6 145 841 (by decide) (by decide) (by decide) plan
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

#print axioms square_145

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
