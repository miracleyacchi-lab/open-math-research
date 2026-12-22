import Band91Arm0NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm0_normWords17To23_1818 : ∀ i : Fin 7,
    (∑ k : Fin 24, uAllArm01818 ⟨17+i.val, by have := i.isLt; omega⟩ k * wordArm01818 k) =
      pack betaArm1818 (List.ofFn (rAllArm01818 ⟨17+i.val, by have := i.isLt; omega⟩)) +
      1009 * pack betaArm1818 (List.ofFn (qAllArm01818 ⟨17+i.val, by have := i.isLt; omega⟩)) := by
  decide +kernel

#print axioms arm0_normWords17To23_1818
end RectangularH3.LowDeficit.BAND
