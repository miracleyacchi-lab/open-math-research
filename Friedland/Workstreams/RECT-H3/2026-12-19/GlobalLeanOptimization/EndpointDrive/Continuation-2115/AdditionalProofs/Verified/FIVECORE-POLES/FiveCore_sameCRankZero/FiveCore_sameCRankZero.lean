import FiveCorePolesModularRank
import FiveCore_sameC

namespace RectH3.Generated.FiveCore_sameC

theorem cotangentCharZero :
    Function.Injective (cotangentInt.map (Int.castRingHom ℂ)).mulVec := by
  have hcols : cotangentCols = id := by decide +kernel
  have h := cotangentCheck
  rw [←cotangentReadback,hcols] at h
  exact RectangularH3.FiveCorePoles.injective_int_cotangent_of_mod_rows
    cotangentInt cotangentRows cotangentInv h

#print axioms cotangentCharZero

end RectH3.Generated.FiveCore_sameC
