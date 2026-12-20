import PolesPackedAug2RankSplit
import PolesPackedAug2OffsetSplit
import PolesReserveSelectedExact

namespace RectH3.Generated.Poles_Reserve
open RectangularH3.FiveCorePoles

/-- The original 43-row augmented radial array, including the surplus row,
has precisely the kernel of the physical six-coordinate quotient. -/
theorem reserveAug2ActualQuotientExact :
    LinearMap.range (overC aug2A.transpose).mulVecLin =
      LinearMap.ker (overC aug2F).mulVecLin :=
  reserve_quotient_exact_of_selected aug2A aug2F aug2RankRows aug2RankCols aug2RankInv
    aug2RankCheck
    (quotient_onto_of_free aug2F aug2Free aug2Det aug2DetCheck aug2FreeCheck)
    aug2Annihilate (by decide)

#print axioms reserveAug2ActualQuotientExact
end RectH3.Generated.Poles_Reserve
