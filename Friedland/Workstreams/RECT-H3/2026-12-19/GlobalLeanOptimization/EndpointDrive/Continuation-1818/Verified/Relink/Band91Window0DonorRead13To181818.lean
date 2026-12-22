import Band91Window0DonorData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem donor91_read_13_18_1818 : ∀ j : Fin 6,
    pack betaArm1818 (List.ofFn (donor91ArmCached1818 ⟨13+j.val,by have := j.isLt; omega⟩)) = donor91ArmWord1818 ⟨13+j.val,by have := j.isLt; omega⟩ := by
  decide +kernel

#print axioms donor91_read_13_18_1818
end RectangularH3.LowDeficit.BAND
