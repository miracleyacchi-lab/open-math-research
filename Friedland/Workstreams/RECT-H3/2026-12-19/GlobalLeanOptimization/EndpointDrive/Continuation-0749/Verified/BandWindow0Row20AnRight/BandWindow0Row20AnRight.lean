import BandWindow0Row20AnRightScalar0
import BandWindow0Row20AnRightScalar1
import BandWindow0Row20AnRightScalar2
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row20AnRight (j : Fin 3) : (win0A*win0N) 20 (Fin.natAdd 3 j) = 0 := by
  fin_cases j
  · exact win0_row20AnRight0
  · exact win0_row20AnRight1
  · exact win0_row20AnRight2
#print axioms win0_row20AnRight
end RectangularH3.LowDeficit.BAND
