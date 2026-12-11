import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15Rank6

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 15 15 := by
  apply OddSeededLiteral.bounded_of_plan 7 plan (by decide) (by decide) (by decide)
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_15
