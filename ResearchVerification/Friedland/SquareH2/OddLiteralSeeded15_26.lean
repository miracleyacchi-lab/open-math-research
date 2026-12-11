import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26Rank6

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 15 26 := by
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

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26
