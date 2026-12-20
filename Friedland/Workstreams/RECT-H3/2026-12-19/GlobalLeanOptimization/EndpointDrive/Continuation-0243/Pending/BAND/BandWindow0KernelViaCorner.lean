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
import BandWindow0Row19Split2
import BandWindow0Row20Split2
import BandWindow0Row21Split2
import BandWindow0Row22Split2
import BandWindow0Row23Split2
import BandExactNullspaceRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Reconstruct the exact saved nullspace parametrization using only the
leading pivot block and the trailing nine by nine corner. -/
theorem win0_kernel_literal_corner (v : Fin 30 → ZMod 1009) (hv : win0A.mulVec v = 0) :
    win0N.mulVec (fun f => v (win0Split (.inr f))) = v := by
  have hAN : win0A * win0N = 0 := by
    ext i j
    fin_cases i
    · exact win0_An_row0 j
    · exact win0_An_row1 j
    · exact win0_An_row2 j
    · exact win0_An_row3 j
    · exact win0_An_row4 j
    · exact win0_An_row5 j
    · exact win0_An_row6 j
    · exact win0_An_row7 j
    · exact win0_An_row8 j
    · exact win0_An_row9 j
    · exact win0_An_row10 j
    · exact win0_An_row11 j
    · exact win0_An_row12 j
    · exact win0_An_row13 j
    · exact win0_An_row14 j
    · exact win0_An_row15_split j
    · exact win0_An_row16_split j
    · exact win0_An_row17_split j
    · exact win0_An_row18_split j
    · exact win0_An_row19_split j
    · exact win0_An_row20_split j
    · exact win0_An_row21_split j
    · exact win0_An_row22_split j
    · exact win0_An_row23_split j
  have hP := win0_pivot_mulVec_injective_of_corner
  have hP' : Function.Injective (win0A.submatrix id (fun j : Fin 24 => win0Split (.inl j))).mulVec := by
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
  let P := win0A.submatrix id (fun j : Fin 24 => win0Split (.inl j))
  let L := P⁻¹
  have hInv : L * P = 1 := Matrix.nonsing_inv_mul P
    (Matrix.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hP'))
  exact exact_of_free_and_pivot win0A win0N L win0Split
    hAN win0_free_literal (show L * P = 1 from hInv) v hv

#print axioms win0_kernel_literal_corner
end RectangularH3.LowDeficit.BAND
