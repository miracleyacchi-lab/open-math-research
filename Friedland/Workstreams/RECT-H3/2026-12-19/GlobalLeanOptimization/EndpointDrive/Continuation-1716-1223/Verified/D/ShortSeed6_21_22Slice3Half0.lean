import KernelBool
import ShortSeed6_21_22Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q6_21_22_s0_24 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 24 = true := by kernel_bool_refl
theorem Q6_21_22_s1_24 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 24 = true := by kernel_bool_refl
theorem Q6_21_22_s2_24 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 24 = true := by kernel_bool_refl
theorem Q6_21_22_s3_24 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 24 = true := by kernel_bool_refl
theorem Q6_21_22_s0_25 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 25 = true := by kernel_bool_refl
theorem Q6_21_22_s1_25 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 25 = true := by kernel_bool_refl
theorem Q6_21_22_s2_25 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 25 = true := by kernel_bool_refl
theorem Q6_21_22_s3_25 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 25 = true := by kernel_bool_refl
theorem Q6_21_22_s0_26 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 26 = true := by kernel_bool_refl
theorem Q6_21_22_s1_26 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 26 = true := by kernel_bool_refl
theorem Q6_21_22_s2_26 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 26 = true := by kernel_bool_refl
theorem Q6_21_22_s3_26 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 26 = true := by kernel_bool_refl
theorem Q6_21_22_s0_27 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 27 = true := by kernel_bool_refl
theorem Q6_21_22_s1_27 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 27 = true := by kernel_bool_refl
theorem Q6_21_22_s2_27 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 27 = true := by kernel_bool_refl
theorem Q6_21_22_s3_27 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 27 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
