import Band91Arm2NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm2_read12to17_1818 : ∀ k : Fin 6,
    pack betaArm1818 (List.ofFn (armRawNat1818 2 ⟨12+k.val, by have := k.isLt; omega⟩)) =
      wordArm21818 ⟨12+k.val, by have := k.isLt; omega⟩ := by
  decide +kernel

#print axioms arm2_read12to17_1818
end RectangularH3.LowDeficit.BAND
