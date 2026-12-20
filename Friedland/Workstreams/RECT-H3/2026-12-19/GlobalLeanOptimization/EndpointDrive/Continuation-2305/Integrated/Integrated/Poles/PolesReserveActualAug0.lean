import PolesPackedAug0RankSplit
import PolesPackedAug0Offset
import PolesReserveSelectedExact

namespace RectH3.Generated.Poles_Reserve
open RectangularH3.FiveCorePoles

/-- The original 43-row augmented radial array, including the surplus row,
has precisely the kernel of the physical six-coordinate quotient. -/
theorem reserveAug0ActualQuotientExact :
    LinearMap.range (overC aug0A.transpose).mulVecLin =
      LinearMap.ker (overC aug0F).mulVecLin :=
  reserve_quotient_exact_of_selected aug0A aug0F aug0RankRows aug0RankCols aug0RankInv
    aug0RankCheck
    (quotient_onto_of_free aug0F aug0Free aug0Det aug0DetCheck aug0FreeCheck)
    aug0Annihilate (by decide)

#print axioms reserveAug0ActualQuotientExact
end RectH3.Generated.Poles_Reserve
