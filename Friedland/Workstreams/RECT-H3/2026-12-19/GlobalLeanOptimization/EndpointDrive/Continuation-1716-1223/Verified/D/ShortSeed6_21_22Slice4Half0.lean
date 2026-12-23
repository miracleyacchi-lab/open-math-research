import KernelBool
import ShortSeed6_21_22Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q6_21_22_s0_32 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 32 = true := by kernel_bool_refl
theorem Q6_21_22_s1_32 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 32 = true := by kernel_bool_refl
theorem Q6_21_22_s2_32 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 32 = true := by kernel_bool_refl
theorem Q6_21_22_s3_32 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 32 = true := by kernel_bool_refl
theorem Q6_21_22_s0_33 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 33 = true := by kernel_bool_refl
theorem Q6_21_22_s1_33 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 33 = true := by kernel_bool_refl
theorem Q6_21_22_s2_33 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 33 = true := by kernel_bool_refl
theorem Q6_21_22_s3_33 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 33 = true := by kernel_bool_refl
theorem Q6_21_22_s0_34 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 34 = true := by kernel_bool_refl
theorem Q6_21_22_s1_34 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 34 = true := by kernel_bool_refl
theorem Q6_21_22_s2_34 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 34 = true := by kernel_bool_refl
theorem Q6_21_22_s3_34 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 34 = true := by kernel_bool_refl
theorem Q6_21_22_s0_35 : (fun q => testTransposeRow Q6_21_22 Q6_21_22_tr 6 21 q) 35 = true := by kernel_bool_refl
theorem Q6_21_22_s1_35 : (fun q => testFastPartsRow Q6_21_22_red Q6_21_22_tr 6 21 3 5 59 q) 35 = true := by kernel_bool_refl
theorem Q6_21_22_s2_35 : (fun q => checkCacheRow Q6_21_22_red Q6_21_22_cw 6 21 59 q) 35 = true := by kernel_bool_refl
theorem Q6_21_22_s3_35 : (fun q => checkFastRow Q6_21_22 Q6_21_22_cw 22 59 q) 35 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary
