import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25Rank5
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 6) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5] : Fin 6 → ReducedData) i

theorem square_25 : BoundedSquare 12 25 := by
  apply EvenReducedUnits.bounded_of_units 6 25 125
    (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
    · exact normalized5
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
    · exact covers5
  · intro i
    fin_cases i
    · exact unit0
    · exact unit1
    · exact unit2
    · exact unit3
    · exact unit4
    · exact unit5

#print axioms square_25
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
