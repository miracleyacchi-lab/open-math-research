import BandWindow0PhysicalReadback
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
theorem win0_C_read_row8_col25 :
    win0CRead 8 (25 : Fin 34) = win0CArchived 8 (25 : Fin 34) := by
  decide +kernel
#print axioms win0_C_read_row8_col25
end RectangularH3.LowDeficit.BAND
