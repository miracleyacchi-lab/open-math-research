import BandW1Donor1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem bandW1Donor1858Part20 : ∀ i : Fin 4,
    pack betaArm1818 (List.ofFn (bandW1Donor1858Cached ⟨20+i.val,by have := i.isLt; omega⟩)) = bandW1Donor1858Word ⟨20+i.val,by have := i.isLt; omega⟩ := by
  decide +kernel

#print axioms bandW1Donor1858Part20
end RectangularH3.LowDeficit.BAND
