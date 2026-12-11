import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank6
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank7
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank8
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank9
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24Rank10

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 23 24 := by
  apply OddSeededLiteral.bounded_of_plan 11 plan (by decide) (by decide) (by decide)
    (by decide) checked0
  intro i hi
  fin_cases i
  · omega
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24
