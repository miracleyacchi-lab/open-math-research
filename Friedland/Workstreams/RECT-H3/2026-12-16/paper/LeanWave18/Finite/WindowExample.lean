import PackedWindowGrid
import KernelBool
import ShortSeed13_13_30Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem window32_0 : windowCheck Q13_13_30_red 2250 13 13 30 94 32 0 10=true := by kernel_bool_refl
theorem window32_1 : windowCheck Q13_13_30_red 2250 13 13 30 94 32 10 10=true := by kernel_bool_refl
theorem window32_2 : windowCheck Q13_13_30_red 2250 13 13 30 94 32 20 10=true := by kernel_bool_refl
#print axioms window32_0
#print axioms window32_1
#print axioms window32_2
end RectangularH3.QuotientBinary
