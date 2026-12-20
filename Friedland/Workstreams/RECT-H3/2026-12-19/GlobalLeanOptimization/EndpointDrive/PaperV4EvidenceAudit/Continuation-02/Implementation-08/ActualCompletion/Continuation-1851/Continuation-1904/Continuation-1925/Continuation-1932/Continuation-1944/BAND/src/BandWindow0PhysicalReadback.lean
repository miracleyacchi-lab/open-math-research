import BandWindow0PhysicalCRead
import BandWindow0PhysicalWeight
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 2600
set_option maxHeartbeats 2000000

private theorem win0_row_select_mul (A : Matrix
    ({i : Fin 13 // i.val ≠ 0} ⊕ {j : Fin 13 // j.val ≠ 0})
    (Fin 34) (ZMod 1009))
    (W : Matrix (Fin 34) (Fin 30) (ZMod 1009)) :
    (A*W).submatrix win0ArmIndex id = A.submatrix win0ArmIndex id * W := by
  apply Matrix.ext
  intro i j
  rfl

theorem win0_physical_factor :
    win0Physical win0K = win0CRead * win0WSmall :=
  (win0_row_select_mul _ _).trans (congrArg₂ (· * ·) win0_C_physical win0_W_physical)

#print axioms win0_physical_factor
end RectangularH3.LowDeficit.BAND
