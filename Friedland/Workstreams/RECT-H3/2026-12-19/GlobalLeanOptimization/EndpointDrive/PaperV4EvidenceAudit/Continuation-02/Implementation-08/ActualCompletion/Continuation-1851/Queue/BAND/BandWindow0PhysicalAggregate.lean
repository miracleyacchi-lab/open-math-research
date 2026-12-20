import BandWindow0PhysicalRow0
import BandWindow0PhysicalRow1
import BandWindow0PhysicalRow2
import BandWindow0PhysicalRow3
import BandWindow0PhysicalRow4
import BandWindow0PhysicalRow5
import BandWindow0PhysicalRow6
import BandWindow0PhysicalRow7
import BandWindow0PhysicalRow8
import BandWindow0PhysicalRow9
import BandWindow0PhysicalRow10
import BandWindow0PhysicalRow11
import BandWindow0PhysicalRow12
import BandWindow0PhysicalRow13
import BandWindow0PhysicalRow14
import BandWindow0PhysicalRow15
import BandWindow0PhysicalRow16
import BandWindow0PhysicalRow17
import BandWindow0PhysicalRow18
import BandWindow0PhysicalRow19
import BandWindow0PhysicalRow20
import BandWindow0PhysicalRow21
import BandWindow0PhysicalRow22
import BandWindow0PhysicalRow23
import BandWindow0ExactAggregate
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_C_read :
    win0CRead=win0CArchived := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact win0_C_read_row0 j
  · exact win0_C_read_row1 j
  · exact win0_C_read_row2 j
  · exact win0_C_read_row3 j
  · exact win0_C_read_row4 j
  · exact win0_C_read_row5 j
  · exact win0_C_read_row6 j
  · exact win0_C_read_row7 j
  · exact win0_C_read_row8 j
  · exact win0_C_read_row9 j
  · exact win0_C_read_row10 j
  · exact win0_C_read_row11 j
  · exact win0_C_read_row12 j
  · exact win0_C_read_row13 j
  · exact win0_C_read_row14 j
  · exact win0_C_read_row15 j
  · exact win0_C_read_row16 j
  · exact win0_C_read_row17 j
  · exact win0_C_read_row18 j
  · exact win0_C_read_row19 j
  · exact win0_C_read_row20 j
  · exact win0_C_read_row21 j
  · exact win0_C_read_row22 j
  · exact win0_C_read_row23 j
theorem win0_CW_read :
    win0CArchived*win0WSmall=win0A := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact win0_CW_row0 j
  · exact win0_CW_row1 j
  · exact win0_CW_row2 j
  · exact win0_CW_row3 j
  · exact win0_CW_row4 j
  · exact win0_CW_row5 j
  · exact win0_CW_row6 j
  · exact win0_CW_row7 j
  · exact win0_CW_row8 j
  · exact win0_CW_row9 j
  · exact win0_CW_row10 j
  · exact win0_CW_row11 j
  · exact win0_CW_row12 j
  · exact win0_CW_row13 j
  · exact win0_CW_row14 j
  · exact win0_CW_row15 j
  · exact win0_CW_row16 j
  · exact win0_CW_row17 j
  · exact win0_CW_row18 j
  · exact win0_CW_row19 j
  · exact win0_CW_row20 j
  · exact win0_CW_row21 j
  · exact win0_CW_row22 j
  · exact win0_CW_row23 j
theorem win0_actual_matrix : win0Physical win0K=win0A := by
  rw [win0_physical_factor,win0_C_read,win0_CW_read]

theorem win0_actual_kernel (v : Fin 30 → ZMod 1009)
    (hv : (win0Physical win0K).mulVec v = 0) :
    win0N.mulVec (fun f => v (win0Split (.inr f)))=v :=
  win0_physical_exact_of_receipts win0K win0_actual_matrix
    win0_annihilation_literal win0_pivots_literal v hv

#print axioms win0_actual_kernel
end RectangularH3.LowDeficit.BAND
