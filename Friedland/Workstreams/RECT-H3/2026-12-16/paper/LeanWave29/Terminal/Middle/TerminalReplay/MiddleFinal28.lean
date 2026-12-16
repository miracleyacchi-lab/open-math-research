import MiddleResidualBridge28
import NarrowFinal28
import U35Final

namespace RectangularH3

/-- The three unconditional narrow middle fields of the original paper
interface are all supplied. The remaining ten fields are explicit and
this statement is exactly equivalent to the original H3. -/
theorem official_iff_without_narrow_middle28 :
    H3Exact ↔ PaperWithoutNarrowMiddle28 :=
  official_iff_without_narrow_middle_of_upper28
    SplitBatch27.Narrow.smallUpper34 SplitBatch27.Upper35.smallUpper35

#print axioms official_iff_without_narrow_middle28
end RectangularH3
