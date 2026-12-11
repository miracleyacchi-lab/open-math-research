import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank6
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank7
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank8
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank9
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23Rank10

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 23 23 := by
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

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23
