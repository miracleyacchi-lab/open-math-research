import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank8
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank9
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Rank10
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 11) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5,reduced6,reduced7,reduced8,reduced9,reduced10] : Fin 11 → ReducedData) i

theorem square_25 : BoundedSquare 22 25 := by
  apply EvenReducedUnits.bounded_of_units 11 25 197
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
    · exact normalized10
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
    · exact covers10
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
    · exact unit10

#print axioms square_25
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
