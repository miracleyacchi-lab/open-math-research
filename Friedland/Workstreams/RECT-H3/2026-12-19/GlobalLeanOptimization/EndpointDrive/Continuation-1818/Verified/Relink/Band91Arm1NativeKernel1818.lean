import BandNormalizedKernelBridge1200
import Band91Arm1AllNorm1818
import Band91Arm1NormalizePivots1818
import Band91Arm1NormalizeFree1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def arm1PhysicalMatrix1818 : Matrix (Fin 24) (Fin 35) (ZMod 1009) :=
  armPhysical1818 1

def arm1NormalizeLeft1818 : Matrix (Fin 24) (Fin 24) (ZMod 1009) :=
  fun i j => (uAllArm11818 i j : ZMod 1009)

theorem arm1_matrix_mul1818 (i : Fin 24) (v : Fin 35) :
    (arm1NormalizeLeft1818 * arm1PhysicalMatrix1818) i v =
      (rAllArm11818 i v : ZMod 1009) :=
  (Matrix.mul_apply (M:=arm1NormalizeLeft1818) (N:=arm1PhysicalMatrix1818) (i:=i) (k:=v)).trans
    (normalized_arm1_exact1818 i v)

attribute [local irreducible] arm1PhysicalMatrix1818 arm1NormalizeLeft1818 armPhysical1818
  nArm11818 uAllArm11818 rAllArm11818 arm1Index1818

theorem arm1_kernel_reconstruct1818 (x : Fin 35 → ZMod 1009)
    (hx : Matrix.mulVec arm1PhysicalMatrix1818 x = 0) :
    nArm11818.mulVec (fun f => x (arm1Index1818 (.inr f))) = x := by
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 11) :
      (arm1NormalizeLeft1818 * arm1PhysicalMatrix1818) i (arm1Index1818 j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
          (fun q => -nArm11818 (arm1Index1818 (.inl i)) q) := by
    cases j with
    | inl j => exact (arm1_matrix_mul1818 i (arm1Index1818 (.inl j))).trans (arm1_pivotRhs1818 i j)
    | inr j => exact (arm1_matrix_mul1818 i (arm1Index1818 (.inr j))).trans (arm1_freeRhs1818 i j)
  exact kernel_reconstruct_of_normalized_table1200 arm1PhysicalMatrix1818
    nArm11818 arm1NormalizeLeft1818 arm1Index1818 arm1_freeRows1818 hn x hx

#print axioms arm1_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
