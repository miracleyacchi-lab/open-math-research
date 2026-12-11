import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank6
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank7
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank8
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26Rank9

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 21 26 := by
  apply OddSeededLiteral.bounded_of_plan 10 plan (by decide) (by decide) (by decide)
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26
