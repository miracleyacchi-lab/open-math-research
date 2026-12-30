import QRFixedKey03OriginalPhysicalBaseV4_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem cinv:M*Minv=1 := by decide +kernel
#print axioms cinv
end
end RectangularH3.FAOriginalQR2039.FixedKey03
