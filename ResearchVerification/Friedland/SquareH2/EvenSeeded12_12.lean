import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12Rank5
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 6) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5] : Fin 6 → ReducedData) i

theorem square_12 : BoundedSquare 12 12 := by
  apply EvenReducedUnits.bounded_of_units 6 12 51
    (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
    · exact compactNormalized0
    · exact compactNormalized1
    · exact compactNormalized2
    · exact compactNormalized3
    · exact compactNormalized4
    · exact compactNormalized5
  · intro i
    fin_cases i
    · exact compactCovers0
    · exact compactCovers1
    · exact compactCovers2
    · exact compactCovers3
    · exact compactCovers4
    · exact compactCovers5
  · intro i
    fin_cases i
    · exact unit0
    · exact unit1
    · exact unit2
    · exact unit3
    · exact unit4
    · exact unit5

#print axioms square_12
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
