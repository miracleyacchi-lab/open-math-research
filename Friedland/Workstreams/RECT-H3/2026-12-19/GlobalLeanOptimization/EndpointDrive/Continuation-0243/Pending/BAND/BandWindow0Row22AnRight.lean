import BandWindow0ExactData
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem win0_row22AnRight (j : Fin 3) : (win0A*win0N) 22 (Fin.natAdd 3 j) = 0 := by
  fin_cases j <;> decide +kernel
#print axioms win0_row22AnRight
end RectangularH3.LowDeficit.BAND
