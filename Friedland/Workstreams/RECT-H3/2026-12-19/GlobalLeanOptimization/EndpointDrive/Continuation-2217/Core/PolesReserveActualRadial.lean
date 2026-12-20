import PolesPackedRadialRankSplit
import PolesPackedRadialOffsetSplit
import FiveCorePolesRadial

namespace RectH3.Generated.Poles_Reserve
open RectangularH3.FiveCorePoles

theorem reserveRadialInjectiveC :
    Function.Injective (overC reserveRadial.transpose).mulVec := by
  have hrow : radialRankRows = id := by decide +kernel
  have h := radialRankCheck
  change radialRankInv *
    (reserveRadial.map (Int.castRingHom (ZMod 1009))).submatrix radialRankRows radialRankCols = 1 at h
  rw [hrow] at h
  exact radial_injective_of_mod_cols reserveRadial radialRankCols radialRankInv h

theorem reserveActualQuotientExact :
    LinearMap.range (overC reserveRadial.transpose).mulVecLin =
      LinearMap.ker (overC radialF).mulVecLin :=
  quotient_exact_of_checked_radial reserveRadial radialF reserveRadialInjectiveC
    (quotient_onto_of_free radialF radialFree radialDet radialDetCheck radialFreeCheck)
    radialAnnihilate (by decide)

#print axioms reserveActualQuotientExact
end RectH3.Generated.Poles_Reserve
