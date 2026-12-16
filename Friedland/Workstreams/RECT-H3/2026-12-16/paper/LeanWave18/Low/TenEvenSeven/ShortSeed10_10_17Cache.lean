import ShortSeed10_10_17Base
import InlineReduced15
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q10_10_17_ub : checksBounds Q10_10_17 867 10 10 49 = true := by kernel_bool_refl
#print axioms Q10_10_17_ub
end RectangularH3.QuotientBinary
