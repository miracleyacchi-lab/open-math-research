import D8ArmAll501552
import BandNormalizedKernelBridge1200
namespace RectangularH3.D8Arm1552.M50
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem actual_arm_containment1552 (z : Fin 57 → ZMod 1009)
    (hz : armsZero1422 actualX actualY (rawMark 50) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 57, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using selected_zero1552 50 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce hfree typed_normalized z hk).symm⟩
#print axioms actual_arm_containment1552

end RectangularH3.D8Arm1552.M50
