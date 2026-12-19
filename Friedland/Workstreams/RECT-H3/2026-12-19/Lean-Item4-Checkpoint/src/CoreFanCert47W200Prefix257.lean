import CoreFanCert47W200Prep248
import CoreFanPrefixGuard256

namespace RectangularH3.FortyEight.SmallWide.Certificate47W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev prefixEmb250 : Fin 7 ↪ Fin 17 := Fin.castLEEmb (by decide)
private def prefixInv250 : Matrix (Fin 7 × Fin 1) (Fin 7) (ZMod 1009) :=
  fun i j => (⟨0x2882382e7de251f5c2e695ffbbb8e86a1d2d81dd992f3e95408d475f6dd255b810f200ff0d90189984e442d3dfe5ba8e49118a5a7eebdf7ccabe28ea18f, 7⟩ : CorePacked200).matrix ((@finProdFinEquiv 7 1) i) j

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
    (fun z : CoreMarkIndex226 10 17 1 → ℂ =>
      Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
        (fanCanonicalPivot234 17 1 7 (by decide))).map (MvPolynomial.eval z)) prefixEmb250).mulVec) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  have hi := preconditions248.2.2.2.2.2
  refine fan_modular_prefix256 (p:=17) (n:=1) (H:=7) (r:=1009) (by decide)
    prefixEmb250 xtInt ytInt F hp ha hi ?_
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨prefixInv250,prefixInv_eq250⟩

#print axioms prefix250
end RectangularH3.FortyEight.SmallWide.Certificate47W200
