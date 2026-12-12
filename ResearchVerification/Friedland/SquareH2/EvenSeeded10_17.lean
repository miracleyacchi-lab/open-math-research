import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Rank4

import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17

open EvenSeededReduced SquareWidthAnchors

def compactData (i : Fin 5) : EvenReducedCertificate.ReducedData :=
  (![Part0.compact,Part1.compact,Part2.compact,Part3.compact,Part4.compact] : Fin 5 → EvenReducedCertificate.ReducedData) i

theorem square_17 : BoundedSquare 10 17 := by
  apply EvenReducedUnits.bounded_of_units 5 17 69 (by decide) (by decide) (by decide) literalLayout compactData
  · intro i
    fin_cases i
    · exact Part0.norm
    · exact Part1.norm
    · exact Part2.norm
    · exact Part3.norm
    · exact Part4.norm
  · intro i
    fin_cases i
    · exact Part0.cover
    · exact Part1.cover
    · exact Part2.cover
    · exact Part3.cover
    · exact Part4.cover
  · intro i
    fin_cases i
    · exact Part0.unit
    · exact Part1.unit
    · exact Part2.unit
    · exact Part3.unit
    · exact Part4.unit

#print axioms square_17

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
