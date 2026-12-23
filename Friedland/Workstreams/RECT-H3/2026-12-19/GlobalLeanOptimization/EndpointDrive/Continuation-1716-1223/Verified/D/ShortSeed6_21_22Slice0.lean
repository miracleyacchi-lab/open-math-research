import KernelBool
import ShortSeed6_21_22Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q6_21_22_s0_0 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 0 = true := by kernel_bool_refl
theorem Q6_21_22_s1_0 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 0 = true := by kernel_bool_refl
theorem Q6_21_22_s2_0 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 0 = true := by kernel_bool_refl
theorem Q6_21_22_s3_0 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 0 = true := by kernel_bool_refl
theorem Q6_21_22_s0_1 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 1 = true := by kernel_bool_refl
theorem Q6_21_22_s1_1 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 1 = true := by kernel_bool_refl
theorem Q6_21_22_s2_1 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 1 = true := by kernel_bool_refl
theorem Q6_21_22_s3_1 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 1 = true := by kernel_bool_refl
theorem Q6_21_22_s0_2 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 2 = true := by kernel_bool_refl
theorem Q6_21_22_s1_2 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 2 = true := by kernel_bool_refl
theorem Q6_21_22_s2_2 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 2 = true := by kernel_bool_refl
theorem Q6_21_22_s3_2 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 2 = true := by kernel_bool_refl
theorem Q6_21_22_s0_3 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 3 = true := by kernel_bool_refl
theorem Q6_21_22_s1_3 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 3 = true := by kernel_bool_refl
theorem Q6_21_22_s2_3 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 3 = true := by kernel_bool_refl
theorem Q6_21_22_s3_3 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 3 = true := by kernel_bool_refl
theorem Q6_21_22_s0_4 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 4 = true := by kernel_bool_refl
theorem Q6_21_22_s1_4 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 4 = true := by kernel_bool_refl
theorem Q6_21_22_s2_4 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 4 = true := by kernel_bool_refl
theorem Q6_21_22_s3_4 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 4 = true := by kernel_bool_refl
theorem Q6_21_22_s0_5 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 5 = true := by kernel_bool_refl
theorem Q6_21_22_s1_5 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 5 = true := by kernel_bool_refl
theorem Q6_21_22_s2_5 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 5 = true := by kernel_bool_refl
theorem Q6_21_22_s3_5 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 5 = true := by kernel_bool_refl
theorem Q6_21_22_s0_6 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 6 = true := by kernel_bool_refl
theorem Q6_21_22_s1_6 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 6 = true := by kernel_bool_refl
theorem Q6_21_22_s2_6 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 6 = true := by kernel_bool_refl
theorem Q6_21_22_s3_6 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 6 = true := by kernel_bool_refl
theorem Q6_21_22_s0_7 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 7 = true := by kernel_bool_refl
theorem Q6_21_22_s1_7 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 7 = true := by kernel_bool_refl
theorem Q6_21_22_s2_7 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 7 = true := by kernel_bool_refl
theorem Q6_21_22_s3_7 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 7 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
