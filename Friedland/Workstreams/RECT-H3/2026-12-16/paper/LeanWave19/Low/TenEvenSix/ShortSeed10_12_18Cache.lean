import ShortSeed10_12_18Base
import InlineReduced15
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem Q10_12_18_ub : checksBounds Q10_12_18 1134 10 12 57 = true := by kernel_bool_refl
#print axioms Q10_12_18_ub
end RectangularH3.QuotientBinary
