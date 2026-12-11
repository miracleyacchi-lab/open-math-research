import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17Rank6

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 15 17 := by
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

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_17
