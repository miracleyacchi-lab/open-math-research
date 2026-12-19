import CenteredPairedWidthRange
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
theorem range_25_33_ok : checkWidthRange 25 33 2 = true := by decide +kernel
#print axioms range_25_33_ok
end RectangularH3.Centered.ResidueGridAudit
