import Band91Window0WeightedBlock1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window0_vread31To34_1818 : ∀ t : Fin 4,
    pack betaWindow01818 (List.ofFn (window0VNat1818 ⟨31+t.val,by have := t.isLt; omega⟩)) = win0VWord1818 ⟨31+t.val,by have := t.isLt; omega⟩ := by
  decide +kernel

#print axioms window0_vread31To34_1818
end RectangularH3.LowDeficit.BAND
