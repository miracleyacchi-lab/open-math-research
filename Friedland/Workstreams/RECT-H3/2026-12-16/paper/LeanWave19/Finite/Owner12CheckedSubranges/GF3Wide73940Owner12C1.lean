import GF3Wide73940Owner12Data
import Packed3FastGeometryCore
import GF3Wide73940RadialData
import KernelBool
import FastOwnerWindows
namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relarm200 : verifyOwnerArmWindow A x y 12 200 40 = true := by kernel_bool_refl
theorem relarm240 : verifyOwnerArmWindow A x y 12 240 33 = true := by kernel_bool_refl
theorem relflat0 : checkFlatWindows J G S 46 99 0 40 = true := by kernel_bool_refl
theorem relflat40 : checkFlatWindows J G S 46 99 40 40 = true := by kernel_bool_refl
theorem relflat80 : checkFlatWindows J G S 46 99 80 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12
