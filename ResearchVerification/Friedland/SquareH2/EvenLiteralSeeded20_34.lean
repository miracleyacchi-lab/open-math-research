import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Rank9

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34

open EvenSeededReduced SquareWidthAnchors

theorem square_34 : BoundedSquare 20 34 := by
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

#print axioms square_34

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34
