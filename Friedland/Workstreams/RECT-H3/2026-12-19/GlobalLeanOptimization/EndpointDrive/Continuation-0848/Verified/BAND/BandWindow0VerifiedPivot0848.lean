import BandWindow0ANLiteral
import BandWindow0RemainingCorner
import BandWindow0ExactRow0
import BandWindow0ExactRow1
import BandWindow0ExactRow2
import BandWindow0ExactRow3
import BandWindow0ExactRow4
import BandWindow0ExactRow5
import BandWindow0ExactRow6
import BandWindow0ExactRow7
import BandWindow0ExactRow8
import BandWindow0ExactRow9
import BandWindow0ExactRow10
import BandWindow0ExactRow11
import BandWindow0ExactRow12
import BandWindow0ExactRow13
import BandWindow0ExactRow14
import BandWindow0Corner0
import BandWindow0Row16Split
import BandWindow0Row17Split
import BandWindow0Row18Split2
import BandWindow0Row19AnMerge
import BandWindow0Row19CornerMerge
import BandWindow0Row20AnMerge
import BandWindow0Row20CornerMerge
import BandWindow0Row21AnMerge
import BandWindow0Row21CornerMerge
import BandWindow0Row22AnMerge
import BandWindow0Row22CornerMerge
import BandWindow0Row23AnMerge
import BandWindow0Row23CornerMerge
namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The archived pivot columns are injective by the accepted top and
right-corner receipts, with no test of the lower left block. -/
theorem win0_pivot_injective_0848 :
    Function.Injective (win0A.submatrix id (fun j : Fin 24 => win0Split (.inl j))).mulVec := by
  have hP := win0_pivot_mulVec_injective_of_corner
  apply hP
  · intro i j
    fin_cases i
    · exact win0_LA_row0 j
    · exact win0_LA_row1 j
    · exact win0_LA_row2 j
    · exact win0_LA_row3 j
    · exact win0_LA_row4 j
    · exact win0_LA_row5 j
    · exact win0_LA_row6 j
    · exact win0_LA_row7 j
    · exact win0_LA_row8 j
    · exact win0_LA_row9 j
    · exact win0_LA_row10 j
    · exact win0_LA_row11 j
    · exact win0_LA_row12 j
    · exact win0_LA_row13 j
    · exact win0_LA_row14 j
  · intro i j
    fin_cases i
    · exact win0_LA_corner0 j
    · exact win0_LA_corner1 j
    · exact win0_LA_corner2 j
    · exact win0_LA_corner3 j
    · exact win0_LA_corner4 j
    · exact win0_LA_corner5 j
    · exact win0_LA_corner6 j
    · exact win0_LA_corner7 j
    · exact win0_LA_corner8 j
#print axioms win0_pivot_injective_0848
end RectangularH3.LowDeficit.BAND
