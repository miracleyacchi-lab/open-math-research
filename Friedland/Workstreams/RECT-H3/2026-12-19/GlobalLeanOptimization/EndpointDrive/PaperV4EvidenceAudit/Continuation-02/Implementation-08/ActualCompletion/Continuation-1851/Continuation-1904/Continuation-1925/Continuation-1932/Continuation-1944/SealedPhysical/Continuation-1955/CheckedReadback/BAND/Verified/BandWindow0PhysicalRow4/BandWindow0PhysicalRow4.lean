import BandWindow0PhysicalReadback
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem win0_C_read_row4 (f : Fin 34) :
    win0CRead 4 f=win0CArchived 4 f := by
  fin_cases f <;> decide +kernel
theorem win0_CW_row4 (f : Fin 30) :
    (win0CArchived*win0WSmall) 4 f=win0A 4 f := by
  fin_cases f <;> decide +kernel
end RectangularH3.LowDeficit.BAND
