import CenteredGroupedWidthRange

namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000
theorem group_25_73_3_ok : checkGroupedRange 25 73 3=true := by decide +kernel
#print axioms group_25_73_3_ok
end RectangularH3.Centered.ResidueGridAudit
