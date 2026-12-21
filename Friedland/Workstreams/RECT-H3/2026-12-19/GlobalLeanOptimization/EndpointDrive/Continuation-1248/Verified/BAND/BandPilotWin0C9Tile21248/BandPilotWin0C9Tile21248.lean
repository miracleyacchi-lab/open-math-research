import BandPilotWin0C9Tile01248
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem win0_C9_actual_tile2_1248 (j : Fin 8) :
    win0CRead 9 (⟨16+j.val, by omega⟩ : Fin 34) =
      win0C9Tape1248 (⟨16+j.val, by omega⟩ : Fin 34) := by
  rw [win0_C9_sparse1226]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases j <;> rfl

#print axioms win0_C9_actual_tile2_1248
end RectangularH3.LowDeficit.BAND
