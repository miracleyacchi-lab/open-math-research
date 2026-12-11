import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank9
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank10

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

open EvenSeededReduced SquareWidthAnchors

theorem square_25 : BoundedSquare 22 25 := by
  apply EvenSeededLiteral.bounded_of_plan 11 plan (by decide) (by decide) (by decide)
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
  · exact checked10

#print axioms square_25

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
