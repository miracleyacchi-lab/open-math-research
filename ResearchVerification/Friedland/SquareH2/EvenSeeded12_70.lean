import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Rank5

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_70

open EvenSeededReduced SquareWidthAnchors

theorem square_70 : BoundedSquare 12 70 := by
  apply bounded_of_plan 6 70 392 (by decide) (by decide) (by decide) plan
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

#print axioms square_70

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_70
