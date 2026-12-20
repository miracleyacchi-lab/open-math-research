import G29RowTile0A1050B1012M4N16Numeric
import G29LeadingStripCoordinates
namespace RectangularH3.External.G29.Multi0A1050B1012M4N16
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem pointReceipt : ∀ i,
    fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val = pair i := by decide +kernel
private theorem xReceipt : ∀ i, (crossXNat01 0 (pair i).1)[22]! = sx i := by decide +kernel
private theorem yReceipt : ∀ i (j : Fin 16), (crossYNat01 0 (pair i).2)[0+j.val]! = sy i j :=
  by decide +kernel
theorem exactRead (i : Fin 4) (j : Fin 16) :
    leadingNatEntry01 0 (ri i) (cj j) = sx i*sy i j%1009 := by
  have h := leading_strip_read 0 (ri i) (p:=22) (q:=0) (by decide) (by decide) (by decide) j
  change _ = (crossXNat01 0 (fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val).1)[22]! *
    (crossYNat01 0 (fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val).2)[0+j.val]! % 1009 at h
  rw [pointReceipt, xReceipt, yReceipt] at h
  exact h
#print axioms exactRead
end
end RectangularH3.External.G29.Multi0A1050B1012M4N16
