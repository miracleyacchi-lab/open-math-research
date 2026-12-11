import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank9

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21

open EvenSeededReduced SquareWidthAnchors

theorem square_21 : BoundedSquare 20 21 := by
  apply EvenSeededLiteral.bounded_of_plan 10 plan (by decide) (by decide) (by decide)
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
  · exact checked9

#print axioms square_21

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
