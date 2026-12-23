import KernelBool
import ShortSeed6_21_22Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q6_21_22_s0_8 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 8 = true := by kernel_bool_refl
theorem Q6_21_22_s1_8 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 8 = true := by kernel_bool_refl
theorem Q6_21_22_s2_8 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 8 = true := by kernel_bool_refl
theorem Q6_21_22_s3_8 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 8 = true := by kernel_bool_refl
theorem Q6_21_22_s0_9 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 9 = true := by kernel_bool_refl
theorem Q6_21_22_s1_9 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 9 = true := by kernel_bool_refl
theorem Q6_21_22_s2_9 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 9 = true := by kernel_bool_refl
theorem Q6_21_22_s3_9 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 9 = true := by kernel_bool_refl
theorem Q6_21_22_s0_10 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 10 = true := by kernel_bool_refl
theorem Q6_21_22_s1_10 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 10 = true := by kernel_bool_refl
theorem Q6_21_22_s2_10 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 10 = true := by kernel_bool_refl
theorem Q6_21_22_s3_10 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 10 = true := by kernel_bool_refl
theorem Q6_21_22_s0_11 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 11 = true := by kernel_bool_refl
theorem Q6_21_22_s1_11 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 11 = true := by kernel_bool_refl
theorem Q6_21_22_s2_11 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 11 = true := by kernel_bool_refl
theorem Q6_21_22_s3_11 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 11 = true := by kernel_bool_refl
theorem Q6_21_22_s0_12 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 12 = true := by kernel_bool_refl
theorem Q6_21_22_s1_12 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 12 = true := by kernel_bool_refl
theorem Q6_21_22_s2_12 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 12 = true := by kernel_bool_refl
theorem Q6_21_22_s3_12 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 12 = true := by kernel_bool_refl
theorem Q6_21_22_s0_13 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 13 = true := by kernel_bool_refl
theorem Q6_21_22_s1_13 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 13 = true := by kernel_bool_refl
theorem Q6_21_22_s2_13 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 13 = true := by kernel_bool_refl
theorem Q6_21_22_s3_13 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 13 = true := by kernel_bool_refl
theorem Q6_21_22_s0_14 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 14 = true := by kernel_bool_refl
theorem Q6_21_22_s1_14 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 14 = true := by kernel_bool_refl
theorem Q6_21_22_s2_14 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 14 = true := by kernel_bool_refl
theorem Q6_21_22_s3_14 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 14 = true := by kernel_bool_refl
theorem Q6_21_22_s0_15 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 15 = true := by kernel_bool_refl
theorem Q6_21_22_s1_15 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 15 = true := by kernel_bool_refl
theorem Q6_21_22_s2_15 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 15 = true := by kernel_bool_refl
theorem Q6_21_22_s3_15 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 15 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
