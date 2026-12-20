import FiveCorePolesRadial
import FiveCore_sameARankZero
import FiveCore_sameAActualRowMaps
import FiveCore_sameAActualChecks

namespace RectH3.Generated.FiveCore_sameA
open RectangularH3.FiveCorePoles

theorem sourceRadialInjectiveC :
    Function.Injective (overC sourceRadial.transpose).mulVec := by
  have hrow : sourceRankRows = id := by decide +kernel
  have h := sourceRankCheck
  rw [hrow] at h
  exact radial_injective_of_mod_cols sourceRadial sourceRankCols sourceRankInv h

theorem actualSourceQuotientExact :
    LinearMap.range (overC sourceRadial.transpose).mulVecLin =
      LinearMap.ker (overC sourceF).mulVecLin :=
  quotient_exact_of_checked_radial sourceRadial sourceF sourceRadialInjectiveC
    (quotient_onto_of_free sourceF sourceFree sourceDet sourceDetCheck sourceFreeCheck)
    sourceAnnihilate (by decide)
#print axioms actualSourceQuotientExact

end RectH3.Generated.FiveCore_sameA
