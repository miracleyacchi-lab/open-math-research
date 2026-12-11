import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20Rank9

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20

open EvenSeededReduced SquareWidthAnchors

theorem square_20 : BoundedSquare 20 20 := by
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

#print axioms square_20

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20
