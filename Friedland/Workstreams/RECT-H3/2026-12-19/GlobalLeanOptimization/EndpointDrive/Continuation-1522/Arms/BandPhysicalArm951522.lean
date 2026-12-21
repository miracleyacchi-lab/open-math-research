import BandArmNormPremises01522
import BandNormalizedKernelBridge1200

namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M0Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark95_arm_containment1522 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 0) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 0 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark95_arm_containment1522
end RectangularH3.BandCoordinate1522
