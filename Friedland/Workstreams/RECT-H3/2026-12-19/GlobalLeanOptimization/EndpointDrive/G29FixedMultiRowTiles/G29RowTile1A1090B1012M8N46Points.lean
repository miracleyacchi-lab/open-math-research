import G29RowTile1A1090B1012M8N46Numeric
import G29OrdinaryFastPoints
import G29PivotFixtures
namespace RectangularH3.External.G29.Multi1A1090B1012M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

theorem pointReceipt : ∀ i,
    fastPointPair01 1 (pivotRowPerm01 1 (ri i)).val = pair i := by decide +kernel
#print axioms pointReceipt
end
end RectangularH3.External.G29.Multi1A1090B1012M8N46
