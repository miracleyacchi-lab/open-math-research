import CenteredGroupedWidthRange

namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000
theorem group_26_30_4_ok : checkGroupedRange 26 30 4=true := by decide +kernel
#print axioms group_26_30_4_ok
end RectangularH3.Centered.ResidueGridAudit
