import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37Rank4
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_37
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin 5) : ReducedData :=
  (![reduced0,reduced1,reduced2,reduced3,reduced4] : Fin 5 → ReducedData) i

theorem square_37 : BoundedSquare 10 37 := by
  apply EvenReducedUnits.bounded_of_units 5 37 167
    (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
    · exact normalized4
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
    · exact covers4
  · intro i
    fin_cases i
    · exact unit0
    · exact unit1
    · exact unit2
    · exact unit3
    · exact unit4

#print axioms square_37
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_37
