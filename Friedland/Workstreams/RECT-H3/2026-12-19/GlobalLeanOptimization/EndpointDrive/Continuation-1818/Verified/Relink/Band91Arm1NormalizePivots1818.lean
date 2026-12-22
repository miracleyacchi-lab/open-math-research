import Band91Arm1NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm1_pivotRhs1818 : ∀ (i : Fin 24) (j : Fin 24),
    (rAllArm11818 i (arm1Index1818 (.inl j)) : ZMod 1009) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i j := by
  have h : ∀ (i j : Fin 24),
      (rAllArm11818 i (arm1Index1818 (.inl j)) : ZMod 1009) =
        (if i = j then 1 else 0 : ZMod 1009) := by
    decide +kernel
  intro i j
  simpa only [Matrix.one_apply] using h i j




#print axioms arm1_pivotRhs1818
end RectangularH3.LowDeficit.BAND
