import KernelBool
import ShortSeed10_12_18Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q10_12_18_s0_60 : (fun q => labelsRow Q10_12_18_red Q10_12_18_xt1 Q10_12_18_yt1 10 12 q) 60 = true := by kernel_bool_refl
theorem Q10_12_18_s1_60 : (fun q => labelsProductCheck Q10_12_18_red 1134 10 12 18 57 q) 60 = true := by kernel_bool_refl
theorem Q10_12_18_s0_61 : (fun q => labelsRow Q10_12_18_red Q10_12_18_xt1 Q10_12_18_yt1 10 12 q) 61 = true := by kernel_bool_refl
theorem Q10_12_18_s1_61 : (fun q => labelsProductCheck Q10_12_18_red 1134 10 12 18 57 q) 61 = true := by kernel_bool_refl
theorem Q10_12_18_s0_62 : (fun q => labelsRow Q10_12_18_red Q10_12_18_xt1 Q10_12_18_yt1 10 12 q) 62 = true := by kernel_bool_refl
theorem Q10_12_18_s1_62 : (fun q => labelsProductCheck Q10_12_18_red 1134 10 12 18 57 q) 62 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
