import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank5
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Rank6
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 7) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5,reduced6] : Fin 7 → ReducedData) i

theorem square_21 : BoundedSquare 14 21 := by
  apply EvenReducedUnits.bounded_of_units 7 21 115
    (by decide) (by decide) (by decide) compactLayout compactData
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
    · exact normalized6
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
    · exact covers6
  · intro i
    fin_cases i
    · exact unit0
    · exact unit1
    · exact unit2
    · exact unit3
    · exact unit4
    · exact unit5
    · exact unit6

#print axioms square_21
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
