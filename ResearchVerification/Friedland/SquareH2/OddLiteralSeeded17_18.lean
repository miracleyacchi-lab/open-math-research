import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank0
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank1
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank2
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank3
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank4
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank5
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank6
import ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18Rank7

namespace ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18

open EvenSeededReduced SquareWidthAnchors

theorem square : BoundedSquare 17 18 := by
  apply OddSeededLiteral.bounded_of_plan 8 plan (by decide) (by decide) (by decide)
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

#print axioms square

end ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_18
