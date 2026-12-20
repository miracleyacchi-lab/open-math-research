import PolesPackedAug1RankSplit
import PolesPackedAug1OffsetSplit
import PolesReserveSelectedExact

namespace RectH3.Generated.Poles_Reserve
open RectangularH3.FiveCorePoles

/-- The original 43-row augmented radial array, including the surplus row,
has precisely the kernel of the physical six-coordinate quotient. -/
theorem reserveAug1ActualQuotientExact :
    LinearMap.range (overC aug1A.transpose).mulVecLin =
      LinearMap.ker (overC aug1F).mulVecLin :=
  reserve_quotient_exact_of_selected aug1A aug1F aug1RankRows aug1RankCols aug1RankInv
    aug1RankCheck
    (quotient_onto_of_free aug1F aug1Free aug1Det aug1DetCheck aug1FreeCheck)
    aug1Annihilate (by decide)

#print axioms reserveAug1ActualQuotientExact
end RectH3.Generated.Poles_Reserve
