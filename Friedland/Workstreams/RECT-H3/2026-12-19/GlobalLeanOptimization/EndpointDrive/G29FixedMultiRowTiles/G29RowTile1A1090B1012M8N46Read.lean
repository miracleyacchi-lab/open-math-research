import G29RowTile1A1090B1012M8N46Points
import G29RowTile1A1090B1012M8N46Factors
import G29RowTile1A1090B1012M8N46Numeric
import G29LeadingStripCoordinates
namespace RectangularH3.External.G29.Multi1A1090B1012M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem exactRead (i : Fin 8) (j : Fin 46) :
    leadingNatEntry01 1 (ri i) (cj j) = sx i*sy i j%1009 := by
  have h := leading_strip_read 1 (ri i) (p:=22) (q:=0) (by decide) (by decide) (by decide) j
  change _ = (crossXNat01 1 (fastPointPair01 1 (pivotRowPerm01 1 (ri i)).val).1)[22]! *
    (crossYNat01 1 (fastPointPair01 1 (pivotRowPerm01 1 (ri i)).val).2)[0+j.val]! % 1009 at h
  rw [pointReceipt, xReceipt, yReceipt] at h
  exact h
#print axioms exactRead
end
end RectangularH3.External.G29.Multi1A1090B1012M8N46
