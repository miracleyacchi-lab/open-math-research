import G29DirectTile0A0B46M8N46Factors
import G29LeadingStripCoordinates
namespace RectangularH3.External.G29.Direct0A0B46M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem exactRead (i : Fin 8) (j : Fin 46) :
    leadingNatEntry01 0 (ri i) (cj j) = sx i*sy i j%1009 := by
  have h := leading_strip_read 0 (ri i) (p:=1) (q:=0) (by decide) (by decide) (by decide) j
  change _ = (crossXNat01 0 (fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val).1)[1]! *
    (crossYNat01 0 (fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val).2)[0+j.val]! % 1009 at h
  rw [pointReceipt, xReceipt, yReceipt] at h
  exact h
#print axioms exactRead
end
end RectangularH3.External.G29.Direct0A0B46M8N46
