import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Rank9
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 10) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5,reduced6,reduced7,reduced8,reduced9] : Fin 10 → ReducedData) i

theorem square_21 : BoundedSquare 20 21 := by
  apply EvenReducedUnits.bounded_of_units 10 21 147
    (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
    · exact normalized6
    · exact normalized7
    · exact normalized8
    · exact normalized9
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
    · exact covers6
    · exact covers7
    · exact covers8
    · exact covers9
  · intro i
    fin_cases i
    · exact unit0
    · exact unit1
    · exact unit2
    · exact unit3
    · exact unit4
    · exact unit5
    · exact unit6
    · exact unit7
    · exact unit8
    · exact unit9

#print axioms square_21
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
