import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Rank5

import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

/-- Keep the five original sibling witnesses unchanged while piloting
the compact first block. -/
def mixedData (i : Fin 6) : ReducedData :=
  (![reduced0,data 1,data 2,data 3,data 4,data 5] : Fin 6 → ReducedData) i

theorem square_145 : BoundedSquare 12 145 := by
  apply EvenReducedUnits.bounded_of_units 6 145 841
    (by decide) (by decide) (by decide) (layout plan) mixedData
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
    · exact CompactElimination1009.complex_unit _ _ checked1
    · exact CompactElimination1009.complex_unit _ _ checked2
    · exact CompactElimination1009.complex_unit _ _ checked3
    · exact CompactElimination1009.complex_unit _ _ checked4
    · exact CompactElimination1009.complex_unit _ _ checked5

#print axioms square_145

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
