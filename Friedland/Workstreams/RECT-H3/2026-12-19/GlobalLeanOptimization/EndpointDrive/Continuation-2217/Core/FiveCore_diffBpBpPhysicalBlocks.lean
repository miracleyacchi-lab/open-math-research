import FiveCorePolesRadial
import FiveCore_diffBpBpPackedSplit
import FiveCore_diffBpBpActualRowMaps

namespace RectH3.Generated.FiveCore_diffBpBp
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

theorem targetRadialInjectiveC :
    Function.Injective (overC targetRadial.transpose).mulVec := by
  have hrow : targetRankRows = id := by decide +kernel
  have h := targetRankCheck
  rw [hrow] at h
  exact radial_injective_of_mod_cols targetRadial targetRankCols targetRankInv h

theorem actualTargetQuotientExact :
    LinearMap.range (overC targetRadial.transpose).mulVecLin =
      LinearMap.ker (overC targetF).mulVecLin :=
  quotient_exact_of_checked_radial targetRadial targetF targetRadialInjectiveC
    (quotient_onto_of_free targetF targetFree targetDet targetDetCheck targetFreeCheck)
    targetAnnihilate (by decide)
#print axioms actualTargetQuotientExact

end RectH3.Generated.FiveCore_diffBpBp
