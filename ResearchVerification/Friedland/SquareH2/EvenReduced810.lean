import ResearchVerification.Friedland.SquareH2.EvenReduced810Part0Shape
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part0Unit
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part1Shape
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part1Unit
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part2Shape
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part2Unit
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Shape
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Unit
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810
open EvenLiteralCertificate SquareWidthAnchors
open EvenReducedCertificate

def data (i : Fin 4) : ReducedData := (![d0,d1,d2,d3] : Fin 4 → ReducedData) i

theorem square_10 : BoundedSquare 8 10 := by
  apply EvenReducedUnits.bounded_of_units 4 10 31
    (by decide) (by decide) (by decide) layout data
  · intro i
    fin_cases i
    · exact normalized0
    · exact normalized1
    · exact normalized2
    · exact normalized3
  · intro i
    fin_cases i
    · exact covers0
    · exact covers1
    · exact covers2
    · exact covers3
  · intro i
    fin_cases i
    · exact Part0.unit
    · exact Part1.unit
    · exact Part2.unit
    · exact Part3.unit

#print axioms square_10

end ResearchVerification.Friedland.SquareH2.EvenReduced810
