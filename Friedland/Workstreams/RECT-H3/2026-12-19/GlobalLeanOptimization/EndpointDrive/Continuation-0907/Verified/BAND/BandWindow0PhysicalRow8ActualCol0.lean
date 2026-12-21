import BandWindow0PhysicalRow8CWCol0
import BandWindow0PhysicalCRow8Merge
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators
theorem win0_physical_row8_col0 :
    win0Physical win0K 8 (0 : Fin 30) = win0A 8 0 := by
  rw [win0_physical_factor,Matrix.mul_apply]
  calc
    _ = ∑ k : Fin 34, win0CArchived 8 k * win0WSmall k 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [win0_C_read_row8_literals]
    _ = win0A 8 0 := win0_CW_row8_col0
#print axioms win0_physical_row8_col0
end RectangularH3.LowDeficit.BAND
