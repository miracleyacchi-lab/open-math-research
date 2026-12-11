import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21Rank8

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21

open EvenSeededReduced SquareWidthAnchors

theorem square_21 : BoundedSquare 18 21 := by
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

#print axioms square_21

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21
