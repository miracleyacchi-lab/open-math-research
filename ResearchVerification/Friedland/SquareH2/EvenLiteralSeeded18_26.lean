import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank8

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26

open EvenSeededReduced SquareWidthAnchors

theorem square_26 : BoundedSquare 18 26 := by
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

#print axioms square_26

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26
