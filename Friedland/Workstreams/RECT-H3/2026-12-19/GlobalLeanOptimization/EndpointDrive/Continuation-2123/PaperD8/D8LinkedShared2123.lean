import D8LinkedCoreRow02018
import D8LinkedSharedRows2123

namespace RectangularH3.D8Arm1552
open Matrix
open scoped BigOperators

theorem linked_shared_actual2123 :
    linkedL2123 * (linkedQ2018 * sharedH 0) = sharedMat2123 := by
  rw [← Matrix.mul_assoc]
  ext i k
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  exact linked_shared_rows2123 i k

theorem linked_shared_injective2123 :
    Function.Injective (linkedL2123 * (linkedQ2018 * sharedH 0)).mulVec := by
  rw [linked_shared_actual2123]
  intro x y h
  have h' := congrArg sharedInv2123.mulVec h
  simpa only [Matrix.mulVec_mulVec, linked_shared_left_inverse2123, Matrix.one_mulVec] using h'

#print axioms linked_shared_actual2123
#print axioms linked_shared_injective2123
end RectangularH3.D8Arm1552
