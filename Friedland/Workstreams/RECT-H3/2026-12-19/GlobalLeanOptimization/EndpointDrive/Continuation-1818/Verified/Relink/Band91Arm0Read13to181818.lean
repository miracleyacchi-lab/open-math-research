import Band91InitialArmPacked1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arm0_read13to18_1818 : ∀ k : Fin 6, pack betaArm1818 (List.ofFn (armRawNat1818 0 ⟨13+k.val,by have := k.isLt; omega⟩)) = wordArm01818 ⟨13+k.val,by have := k.isLt; omega⟩ := by
  decide +kernel

#print axioms arm0_read13to18_1818
end RectangularH3.LowDeficit.BAND
