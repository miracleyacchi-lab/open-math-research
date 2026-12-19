import CoreFanCert01W200Prep223
import CoreFanPrefixGuard256

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev prefixEmb250 : Fin 4 ↪ Fin 9 := Fin.castLEEmb (by decide)
private def prefixInv250 : Matrix (Fin 4 × Fin 1) (Fin 3) (ZMod 1009) :=
  fun i j => (⟨0x2c7447633f2b187b043ce94, 3⟩ : CorePacked200).matrix ((@finProdFinEquiv 4 1) i) j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem prefixInv_eq250 : fanFramePrefix256 F prefixEmb250 * prefixInv250 = 1 := by
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  revert i j
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem prefix250 : Contact.Generic
    (fun z : CoreMarkIndex226 6 9 1 → ℂ =>
      Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
        (fanCanonicalPivot234 9 1 3 (by decide))).map (MvPolynomial.eval z)) prefixEmb250).mulVec) := by
  have hp := pilotPreconditions.1
  have ha := pilotPreconditions.2.1
  have hi := pilotPreconditions.2.2.2.2.2
  refine fan_modular_prefix256 (p:=9) (n:=1) (H:=3) (r:=1009) (by decide)
    prefixEmb250 xtInt ytInt F hp ha hi ?_
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨prefixInv250,prefixInv_eq250⟩

#print axioms prefix250
end RectangularH3.FortyEight.SmallWide.Certificate01W200
