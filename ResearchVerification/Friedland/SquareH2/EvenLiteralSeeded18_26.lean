import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank7
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Rank8
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

def compactData (i : Fin 9) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5,reduced6,reduced7,reduced8] : Fin 9 → ReducedData) i

theorem square_26 : BoundedSquare 18 26 := by
  apply EvenReducedUnits.bounded_of_units 9 26 179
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

#print axioms square_26
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26
