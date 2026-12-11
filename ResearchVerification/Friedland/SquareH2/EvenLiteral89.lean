import ResearchVerification.Friedland.SquareH2.EvenLiteralUnits
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part0Rank
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1Rank
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part2Rank
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part3Rank

namespace ResearchVerification.Friedland.SquareH2.EvenLiteral89

open EvenLiteralCertificate SquareWidthAnchors

def data (i : Fin 4) : Data := (![d0,d1,d2,d3] : Fin 4 → Data) i

theorem square_9 : BoundedSquare 8 9 := by
  apply EvenLiteralUnits.bounded_of_units 4 9 27 (by decide) (by decide) layout data
  intro i
  fin_cases i
  · exact Part0.unit
  · exact Part1.unit
  · exact Part2.unit
  · exact Part3.unit

#print axioms square_9

end ResearchVerification.Friedland.SquareH2.EvenLiteral89
