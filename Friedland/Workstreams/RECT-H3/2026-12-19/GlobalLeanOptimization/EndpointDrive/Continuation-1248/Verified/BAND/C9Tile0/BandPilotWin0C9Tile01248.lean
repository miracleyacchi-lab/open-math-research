import BandPilotWindow0Row9Sparse1226
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def win0C9Tape1248 (j : Fin 34) : ZMod 1009 :=
  ((#[353,93,65,959,449,32,288,750,998,362,464,602,992,152,621,408,7,249,652,261,869,189,856,859,405,560,642,142,416,283,194,605,100,137] : Array Nat).getD j.val 0 : Nat)

theorem win0_C9_actual_tile0_1248 (j : Fin 8) :
    win0CRead 9 (Fin.castLE (by decide : 8 ≤ 34) j) =
      win0C9Tape1248 (Fin.castLE (by decide : 8 ≤ 34) j) := by
  rw [win0_C9_sparse1226]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases j <;> rfl

#print axioms win0_C9_actual_tile0_1248
end RectangularH3.LowDeficit.BAND
