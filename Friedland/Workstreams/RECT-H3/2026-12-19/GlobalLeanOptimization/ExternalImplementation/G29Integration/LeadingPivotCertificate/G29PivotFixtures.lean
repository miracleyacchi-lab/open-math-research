import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import G29PivotFast0
import G29PivotFast1

namespace RectangularH3.External.G29

/-- The generator has one swap on side 0 and no swaps on side 1. -/
def pivotRowPerm01 (k : Fin 2) : Fin 1103 ≃ Fin 1103 :=
  if k = 0 then Equiv.swap 1051 1052 else Equiv.refl _

def pivotDiag01 (k : Fin 2) (i : Fin 1103) : Nat :=
  if k = 0 then pivotDiag0[i.val]! else pivotDiag1[i.val]!

theorem pivotDiag01_ne_zero (k : Fin 2) (i : Fin 1103) :
    (pivotDiag01 k i : ZMod 1009) ≠ 0 := by
  have h : 0 < pivotDiag01 k i ∧ pivotDiag01 k i < 1009 := by
    unfold pivotDiag01
    split
    · exact pivotDiag0_bounds i
    · exact pivotDiag1_bounds i
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt h.2, ZMod.val_zero] at hval
  exact Nat.ne_of_gt h.1 hval

#print axioms pivotDiag01_ne_zero
end RectangularH3.External.G29
