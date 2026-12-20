import FiveCorePolesRadial
import Poles_ExceptionRankZero
namespace RectH3.Generated.Poles_Exception
open RectangularH3.FiveCorePoles

theorem actualTargetQuotient :
    LinearMap.range (overC targetRadial.transpose).mulVecLin =
      LinearMap.ker (overC targetF).mulVecLin := by
  apply quotient_exact_of_checked_radial targetRadial targetF ?_ ?_ targetAnnihilate (by decide)
  · have hrow : targetRankRows = id := by decide +kernel
    have h := targetRankCheck
    rw [hrow] at h
    exact radial_injective_of_mod_cols targetRadial targetRankCols targetRankInv h
  · exact quotient_onto_of_free targetF targetFree targetDet targetDetCheck targetFreeCheck

#print axioms actualTargetQuotient
end RectH3.Generated.Poles_Exception
