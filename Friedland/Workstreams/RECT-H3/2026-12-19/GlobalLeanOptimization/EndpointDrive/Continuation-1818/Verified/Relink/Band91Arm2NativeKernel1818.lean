import BandNormalizedKernelBridge1200
import Band91Arm2AllNorm1818
import Band91Arm2NormalizePivots1818
import Band91Arm2NormalizeFree1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def arm2PhysicalMatrix1818 : Matrix (Fin 24) (Fin 35) (ZMod 1009) :=
  armPhysical1818 2

def arm2NormalizeLeft1818 : Matrix (Fin 24) (Fin 24) (ZMod 1009) :=
  fun i j => (uAllArm21818 i j : ZMod 1009)

theorem arm2_matrix_mul1818 (i : Fin 24) (v : Fin 35) :
    (arm2NormalizeLeft1818 * arm2PhysicalMatrix1818) i v =
      (rAllArm21818 i v : ZMod 1009) :=
  (Matrix.mul_apply (M:=arm2NormalizeLeft1818) (N:=arm2PhysicalMatrix1818) (i:=i) (k:=v)).trans
    (normalized_arm2_exact1818 i v)

attribute [local irreducible] arm2PhysicalMatrix1818 arm2NormalizeLeft1818 armPhysical1818
  nArm21818 uAllArm21818 rAllArm21818 arm2Index1818

theorem arm2_kernel_reconstruct1818 (x : Fin 35 → ZMod 1009)
    (hx : Matrix.mulVec arm2PhysicalMatrix1818 x = 0) :
    nArm21818.mulVec (fun f => x (arm2Index1818 (.inr f))) = x := by
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 11) :
      (arm2NormalizeLeft1818 * arm2PhysicalMatrix1818) i (arm2Index1818 j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
          (fun q => -nArm21818 (arm2Index1818 (.inl i)) q) := by
    cases j with
    | inl j => exact (arm2_matrix_mul1818 i (arm2Index1818 (.inl j))).trans (arm2_pivotRhs1818 i j)
    | inr j => exact (arm2_matrix_mul1818 i (arm2Index1818 (.inr j))).trans (arm2_freeRhs1818 i j)
  exact kernel_reconstruct_of_normalized_table1200 arm2PhysicalMatrix1818
    nArm21818 arm2NormalizeLeft1818 arm2Index1818 arm2_freeRows1818 hn x hx

#print axioms arm2_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
