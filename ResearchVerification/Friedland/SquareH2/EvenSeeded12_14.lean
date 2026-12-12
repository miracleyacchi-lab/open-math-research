import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14Rank5
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 6) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4,reduced5] : Fin 6 → ReducedData) i

theorem square_14 : BoundedSquare 12 14 := by
  apply EvenReducedUnits.bounded_of_units 6 14 62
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

#print axioms square_14
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
