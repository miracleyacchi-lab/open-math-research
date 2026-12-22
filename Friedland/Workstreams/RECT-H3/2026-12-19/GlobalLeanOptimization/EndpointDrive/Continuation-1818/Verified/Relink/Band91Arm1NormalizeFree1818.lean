import Band91Arm1NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm1_freeRhs1818 : ∀ (i : Fin 24) (j : Fin 11),
    (rAllArm11818 i (arm1Index1818 (.inr j)) : ZMod 1009) =
      -nArm11818 (arm1Index1818 (.inl i)) j := by
  decide +kernel

theorem arm1_freeRows1818 :
    (nArm11818.submatrix (fun f => arm1Index1818 (.inr f)) id) = 1 := by
  have h : ∀ f g : Fin 11, nArm11818 (arm1Index1818 (.inr f)) g =
      (if f = g then 1 else 0 : ZMod 1009) := by
    decide +kernel
  ext f g
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] using h f g




#print axioms arm1_freeRhs1818
#print axioms arm1_freeRows1818
end RectangularH3.LowDeficit.BAND
