import Band91Window0AllNormalized1818
import Band91Window0NormTargets1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def window0NormalizeLeft1818 : Matrix (Fin 24) (Fin 24) (ZMod 1009) :=
  fun i j => (uWindow01818 i j : ZMod 1009)

theorem window0_matrix_mul1818 (i : Fin 24) (v : Fin 33) :
    (window0NormalizeLeft1818 * win0CLiteral1818) i v =
      (rWindow01818 i v : ZMod 1009) :=
  (Matrix.mul_apply (M:=window0NormalizeLeft1818) (N:=win0CLiteral1818) (i:=i) (k:=v)).trans
    (window0_normalized_exact1818 i v)

attribute [local irreducible] win0CLiteral1818 window0NormalizeLeft1818 allWin0CResidue1818
  bWindow01818 uWindow01818 rWindow01818 window0NormIndex1818

theorem window0_kernel_reconstruct1818 (x : Fin 33 → ZMod 1009)
    (hx : Matrix.mulVec win0CLiteral1818 x = 0) :
    bWindow01818.mulVec (fun f => x (window0NormIndex1818 (.inr f))) = x := by
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 9) :
      (window0NormalizeLeft1818 * win0CLiteral1818) i (window0NormIndex1818 j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
          (fun q => -bWindow01818 (window0NormIndex1818 (.inl i)) q) := by
    cases j with
    | inl j => exact (window0_matrix_mul1818 i (window0NormIndex1818 (.inl j))).trans (window0_pivotRhs1818 i j)
    | inr j => exact (window0_matrix_mul1818 i (window0NormIndex1818 (.inr j))).trans (window0_freeRhs1818 i j)
  exact kernel_reconstruct_of_normalized_table1200 win0CLiteral1818
    bWindow01818 window0NormalizeLeft1818 window0NormIndex1818 window0_freeRows1818 hn x hx


#print axioms window0_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
