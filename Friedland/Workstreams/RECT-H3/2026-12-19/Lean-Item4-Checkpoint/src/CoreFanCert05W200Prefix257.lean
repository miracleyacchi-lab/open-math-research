import CoreFanCert05W200Prep248
import CoreFanPrefixGuard256

namespace RectangularH3.FortyEight.SmallWide.Certificate05W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev prefixEmb250 : Fin 4 ↪ Fin 9 := Fin.castLEEmb (by decide)
private def prefixInv250 : Matrix (Fin 4 × Fin 2) (Fin 7) (ZMod 1009) :=
  fun i j => (⟨0x1e2df7b81fdc0e2e91e0a7e2e5d4920202178595b393ebcf21cb38206b3e4fa37cc34d61352a32245440816c1a42237522ccdd5c6399ef306d694b64193, 7⟩ : CorePacked200).matrix ((@finProdFinEquiv 4 2) i) j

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
    (fun z : CoreMarkIndex226 11 9 2 → ℂ =>
      Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
        (fanCanonicalPivot234 9 2 7 (by decide))).map (MvPolynomial.eval z)) prefixEmb250).mulVec) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  have hi := preconditions248.2.2.2.2.2
  refine fan_modular_prefix256 (p:=9) (n:=2) (H:=7) (r:=1009) (by decide)
    prefixEmb250 xtInt ytInt F hp ha hi ?_
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨prefixInv250,prefixInv_eq250⟩

#print axioms prefix250
end RectangularH3.FortyEight.SmallWide.Certificate05W200
