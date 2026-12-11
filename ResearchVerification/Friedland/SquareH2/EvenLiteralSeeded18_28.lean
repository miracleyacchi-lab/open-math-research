import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Rank8

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28

open EvenSeededReduced SquareWidthAnchors

theorem square_28 : BoundedSquare 18 28 := by
  apply EvenSeededLiteral.bounded_of_plan 9 plan (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8

#print axioms square_28

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28
