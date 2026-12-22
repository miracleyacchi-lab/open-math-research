import Band91Arm2NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm2_normWords16To23_1818 : ∀ i : Fin 8,
    (∑ k : Fin 24, uAllArm21818 ⟨16+i.val, by have := i.isLt; omega⟩ k * wordArm21818 k) =
      pack betaArm1818 (List.ofFn (rAllArm21818 ⟨16+i.val, by have := i.isLt; omega⟩)) +
      1009 * pack betaArm1818 (List.ofFn (qAllArm21818 ⟨16+i.val, by have := i.isLt; omega⟩)) := by
  decide +kernel

#print axioms arm2_normWords16To23_1818
end RectangularH3.LowDeficit.BAND
