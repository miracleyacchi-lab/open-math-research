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
import BandWindow0ExactRow15
import BandWindow0ExactRow16
import BandWindow0ExactRow17
import BandWindow0ExactRow18
import BandWindow0ExactRow19
import BandWindow0ExactRow20
import BandWindow0ExactRow21
import BandWindow0ExactRow22
import BandWindow0ExactRow23
import BandWindow0ExactGlue
namespace RectangularH3.LowDeficit.BAND
open Matrix
theorem win0_annihilation_literal : win0A*win0N=0 := by
  apply Matrix.ext
  intro i j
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
  · exact win0_An_row15 j
  · exact win0_An_row16 j
  · exact win0_An_row17 j
  · exact win0_An_row18 j
  · exact win0_An_row19 j
  · exact win0_An_row20 j
  · exact win0_An_row21 j
  · exact win0_An_row22 j
  · exact win0_An_row23 j
theorem win0_pivots_literal :
    (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1 := by
  apply Matrix.ext
  intro i j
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
  · exact win0_LA_row15 j
  · exact win0_LA_row16 j
  · exact win0_LA_row17 j
  · exact win0_LA_row18 j
  · exact win0_LA_row19 j
  · exact win0_LA_row20 j
  · exact win0_LA_row21 j
  · exact win0_LA_row22 j
  · exact win0_LA_row23 j
theorem win0_kernel_literal (v : Fin 30 → ZMod 1009) (hv : win0A.mulVec v=0) :
    win0N.mulVec (fun f => v (win0Split (.inr f)))=v :=
  win0_exact_of_receipts win0_annihilation_literal win0_pivots_literal win0A rfl v hv
#print axioms win0_kernel_literal
end RectangularH3.LowDeficit.BAND
