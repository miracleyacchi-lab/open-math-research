import BandWindow0HAResidual1015
import BandWindow0PhysicalCRow8Merge
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem win0_actual_row8_col8_1031 : win0Physical win0K 8 (8:Fin 30) = win0A 8 8 := by
  apply win0_A_entry_of_literal_receipts1015 _ _ win0_C_read_row8_literals
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl
#print axioms win0_actual_row8_col8_1031

theorem win0_actual_row8_col9_1031 : win0Physical win0K 8 (9:Fin 30) = win0A 8 9 := by
  apply win0_A_entry_of_literal_receipts1015 _ _ win0_C_read_row8_literals
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl
#print axioms win0_actual_row8_col9_1031

theorem win0_actual_row8_col10_1031 : win0Physical win0K 8 (10:Fin 30) = win0A 8 10 := by
  apply win0_A_entry_of_literal_receipts1015 _ _ win0_C_read_row8_literals
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl
#print axioms win0_actual_row8_col10_1031
end RectangularH3.LowDeficit.BAND
