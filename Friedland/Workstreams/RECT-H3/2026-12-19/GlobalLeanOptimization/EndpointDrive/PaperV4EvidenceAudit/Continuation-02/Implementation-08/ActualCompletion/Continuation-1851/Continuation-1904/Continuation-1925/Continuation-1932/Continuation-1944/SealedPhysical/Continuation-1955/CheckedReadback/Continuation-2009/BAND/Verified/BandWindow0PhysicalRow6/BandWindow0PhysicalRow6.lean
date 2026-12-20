import BandWindow0PhysicalReadback
namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
theorem win0_C_read_row6 (f : Fin 34) :
    win0CRead 6 f=win0CArchived 6 f := by
  fin_cases f <;> decide +kernel
theorem win0_CW_row6 (f : Fin 30) :
    (win0CArchived*win0WSmall) 6 f=win0A 6 f := by
  fin_cases f <;> decide +kernel
end RectangularH3.LowDeficit.BAND
