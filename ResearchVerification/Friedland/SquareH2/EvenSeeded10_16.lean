import ResearchVerification.Friedland.SquareH2.EvenReducedUnits
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Rank4

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16

open EvenSeededReduced SquareWidthAnchors EvenReducedCertificate

def compactData (i : Fin 5) : ReducedData :=
  (![Part0.compactData,Part1.compactData,Part2.compactData,Part3.compactData,Part4.compactData] : Fin 5 → ReducedData) i

theorem square_16 : BoundedSquare 10 16 := by
  apply EvenReducedUnits.bounded_of_units 5 16 64 (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
    · exact Part0.compactNormalized
    · exact Part1.compactNormalized
    · exact Part2.compactNormalized
    · exact Part3.compactNormalized
    · exact Part4.compactNormalized
  · intro i
    fin_cases i
    · exact Part0.compactCovers
    · exact Part1.compactCovers
    · exact Part2.compactCovers
    · exact Part3.compactCovers
    · exact Part4.compactCovers
  · intro i
    fin_cases i
    · exact Part0.unit
    · exact Part1.unit
    · exact Part2.unit
    · exact Part3.unit
    · exact Part4.unit

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
