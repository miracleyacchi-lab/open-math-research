import CoreFanCert42W200PhysicalReadback302
import CoreFanCert42W200WholeInverse286

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix

theorem literalReducedRank : Function.Injective reduced.mulVec :=
  core_packed_rows_inj233 reduced pick col pivotCols236 inverseRows236
    physicalReadback286 wholeInverse286
#print axioms literalReducedRank

end RectangularH3.FortyEight.SmallWide.Certificate42W200
