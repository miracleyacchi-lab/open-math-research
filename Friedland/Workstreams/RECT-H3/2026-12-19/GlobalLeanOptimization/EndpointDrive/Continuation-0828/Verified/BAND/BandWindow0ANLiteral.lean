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
import BandWindow0Row20AnMerge
import BandWindow0Row21AnMerge
import BandWindow0Row22AnMerge
import BandWindow0Row23AnMerge
namespace RectangularH3.LowDeficit.BAND
open Matrix
theorem win0_AN_literal : win0A * win0N = 0 := by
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
#print axioms win0_AN_literal
end RectangularH3.LowDeficit.BAND
