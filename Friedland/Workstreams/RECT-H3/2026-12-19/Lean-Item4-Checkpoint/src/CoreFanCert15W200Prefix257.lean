import CoreFanCert15W200Prep248
import CoreFanPrefixGuard256

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev prefixEmb250 : Fin 5 ↪ Fin 12 := Fin.castLEEmb (by decide)
private def prefixInv250 : Matrix (Fin 5 × Fin 2) (Fin 9) (ZMod 1009) :=
  fun i j => (⟨0x1900b40a528eeee1911784f57df4eff9e3776d61c8adb7b63a19d7988b04c08250a378680c74921b8fbd3b1ab50d117f4d12f2bf7d535363c73b9451522c7ca91122e613e88c3647011ebd5b1b0de06318fa1732cdb773ec7958a617f8c491f1ae440154d77, 9⟩ : CorePacked200).matrix ((@finProdFinEquiv 5 2) i) j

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
    (fun z : CoreMarkIndex226 15 12 2 → ℂ =>
      Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
        (fanCanonicalPivot234 12 2 9 (by decide))).map (MvPolynomial.eval z)) prefixEmb250).mulVec) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  have hi := preconditions248.2.2.2.2.2
  refine fan_modular_prefix256 (p:=12) (n:=2) (H:=9) (r:=1009) (by decide)
    prefixEmb250 xtInt ytInt F hp ha hi ?_
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨prefixInv250,prefixInv_eq250⟩

#print axioms prefix250
end RectangularH3.FortyEight.SmallWide.Certificate15W200
