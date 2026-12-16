import GF3Wide73940Owner12Data
import Packed3FastGeometryCore
import GF3Wide73940RadialData
import KernelBool
namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relarm0 : verifyRel A (armsN x y 7 39 12) 46 0 40 = true := by kernel_bool_refl
theorem relarm40 : verifyRel A (armsN x y 7 39 12) 46 40 40 = true := by kernel_bool_refl
theorem relarm80 : verifyRel A (armsN x y 7 39 12) 46 80 40 = true := by kernel_bool_refl
theorem relarm120 : verifyRel A (armsN x y 7 39 12) 46 120 40 = true := by kernel_bool_refl
theorem relarm160 : verifyRel A (armsN x y 7 39 12) 46 160 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12
