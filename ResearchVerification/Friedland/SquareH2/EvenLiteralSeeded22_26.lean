import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank9
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Rank10

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26

open EvenSeededReduced SquareWidthAnchors

theorem square_26 : BoundedSquare 22 26 := by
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

#print axioms square_26

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26
