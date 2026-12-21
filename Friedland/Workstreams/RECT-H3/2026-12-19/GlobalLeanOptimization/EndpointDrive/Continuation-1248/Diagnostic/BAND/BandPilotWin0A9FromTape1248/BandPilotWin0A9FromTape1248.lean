import BandPilotWin0C9TapeJoined1248
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- Window0's mixed row, using an already checked local physical C tape.
The product no longer expands the pair-kernel tape. -/
theorem win0_A9_physical_from_C_tape1248 (j : Fin 30) :
    win0Physical win0K 9 j = win0A 9 j := by
  rw [win0_physical_factor, Matrix.mul_apply]
  simp only [win0_C9_actual_tape1248, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases j <;> rfl

#print axioms win0_A9_physical_from_C_tape1248
end RectangularH3.LowDeficit.BAND
