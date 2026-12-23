import KernelBool
import ShortSeed6_21_22Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q6_21_22_s0_28 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 28 = true := by kernel_bool_refl
theorem Q6_21_22_s1_28 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 28 = true := by kernel_bool_refl
theorem Q6_21_22_s2_28 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 28 = true := by kernel_bool_refl
theorem Q6_21_22_s3_28 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 28 = true := by kernel_bool_refl
theorem Q6_21_22_s0_29 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 29 = true := by kernel_bool_refl
theorem Q6_21_22_s1_29 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 29 = true := by kernel_bool_refl
theorem Q6_21_22_s2_29 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 29 = true := by kernel_bool_refl
theorem Q6_21_22_s3_29 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 29 = true := by kernel_bool_refl
theorem Q6_21_22_s0_30 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 30 = true := by kernel_bool_refl
theorem Q6_21_22_s1_30 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 30 = true := by kernel_bool_refl
theorem Q6_21_22_s2_30 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 30 = true := by kernel_bool_refl
theorem Q6_21_22_s3_30 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 30 = true := by kernel_bool_refl
theorem Q6_21_22_s0_31 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 31 = true := by kernel_bool_refl
theorem Q6_21_22_s1_31 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 31 = true := by kernel_bool_refl
theorem Q6_21_22_s2_31 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 31 = true := by kernel_bool_refl
theorem Q6_21_22_s3_31 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 31 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
