import CenteredGroupedWidth

namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem grouped_a25_b76 : checkGroupedWidth 25 76=true := by decide +kernel
theorem grouped_a25_b99 : checkGroupedWidth 25 99=true := by decide +kernel
#print axioms grouped_a25_b76
#print axioms grouped_a25_b99
end RectangularH3.Centered.ResidueGridAudit
