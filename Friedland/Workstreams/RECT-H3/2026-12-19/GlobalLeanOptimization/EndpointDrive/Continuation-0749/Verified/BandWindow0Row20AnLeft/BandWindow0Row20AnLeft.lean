import BandWindow0Row20AnLeftScalar0
import BandWindow0Row20AnLeftScalar1
import BandWindow0Row20AnLeftScalar2
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row20AnLeft (j : Fin 3) : (win0A*win0N) 20 (Fin.castAdd 3 j) = 0 := by
  fin_cases j
  · exact win0_row20AnLeft0
  · exact win0_row20AnLeft1
  · exact win0_row20AnLeft2
#print axioms win0_row20AnLeft
end RectangularH3.LowDeficit.BAND
