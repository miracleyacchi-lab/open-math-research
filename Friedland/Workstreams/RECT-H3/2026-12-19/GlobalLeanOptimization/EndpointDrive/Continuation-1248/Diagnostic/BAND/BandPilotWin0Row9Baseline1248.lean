import BandPilotWindow0Row9Sparse1226
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A bounded baseline of the missing physical CW readback on mixed row 9. -/
theorem win0_CW9_physical_col0_1248 :
    win0Physical win0K 9 0 = win0A 9 0 := by
  rw [win0_physical_factor, Matrix.mul_apply]
  simp_rw [win0_C9_sparse1226]
  decide +kernel

#print axioms win0_CW9_physical_col0_1248
end RectangularH3.LowDeficit.BAND
