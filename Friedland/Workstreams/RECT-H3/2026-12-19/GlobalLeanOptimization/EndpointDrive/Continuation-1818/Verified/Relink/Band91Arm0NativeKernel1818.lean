import Band91Arm0AllNormalized1818
import Band91Arm0NormalizePivots1818
import Band91Arm0NormalizeFree1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def arm0PhysicalMatrix1818 : Matrix (Fin 24) (Fin 35) (ZMod 1009) :=
  armPhysical1818 0

def arm0NormalizeLeft1818 : Matrix (Fin 24) (Fin 24) (ZMod 1009) :=
  fun i j => (uAllArm01818 i j : ZMod 1009)

theorem arm0_matrix_mul1818 (i : Fin 24) (v : Fin 35) :
    (arm0NormalizeLeft1818 * arm0PhysicalMatrix1818) i v =
      (rAllArm01818 i v : ZMod 1009) :=
  (Matrix.mul_apply (M:=arm0NormalizeLeft1818) (N:=arm0PhysicalMatrix1818) (i:=i) (k:=v)).trans
    (normalized_arm0_exact1818 i v)

attribute [local irreducible] arm0PhysicalMatrix1818 arm0NormalizeLeft1818 armPhysical1818
  nArm01818 uAllArm01818 rAllArm01818 arm0Index1818

theorem arm0_kernel_reconstruct1818 (x : Fin 35 → ZMod 1009)
    (hx : Matrix.mulVec arm0PhysicalMatrix1818 x = 0) :
    nArm01818.mulVec (fun f => x (arm0Index1818 (.inr f))) = x := by
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 11) :
      (arm0NormalizeLeft1818 * arm0PhysicalMatrix1818) i (arm0Index1818 j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
          (fun q => -nArm01818 (arm0Index1818 (.inl i)) q) := by
    cases j with
    | inl j => exact (arm0_matrix_mul1818 i (arm0Index1818 (.inl j))).trans (arm0_pivotRhs1818 i j)
    | inr j => exact (arm0_matrix_mul1818 i (arm0Index1818 (.inr j))).trans (arm0_freeRhs1818 i j)
  exact kernel_reconstruct_of_normalized_table1200 arm0PhysicalMatrix1818
    nArm01818 arm0NormalizeLeft1818 arm0Index1818 arm0_freeRows1818 hn x hx

#print axioms arm0_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
