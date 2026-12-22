import BandW9Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem BandW9Norm1858MatrixMul (i : Fin 24) (j : Fin 26) :
    (BandW9Norm1858L * BandW9Norm1858C) i j = (BandW9Norm1858R i j : ZMod 1009) := by
  have hL (k : Fin 24) : BandW9Norm1858L i k = (BandW9Norm1858A i k : ZMod 1009) := rfl
  have hC (k : Fin 24) : BandW9Norm1858C k j = (BandW9Norm1858B k j : ZMod 1009) := rfl
  exact (Matrix.mul_apply (M:=BandW9Norm1858L) (N:=BandW9Norm1858C) (i:=i) (k:=j)).trans
    (by simpa only [hL,hC] using BandW9Norm1858Exact i j)

attribute [local irreducible] BandW9Norm1858C BandW9Norm1858L BandW9Norm1858Kernel BandW9Norm1858Ix BandW9Norm1858R
theorem BandW9Kernel1858Reconstruct (x : Fin 26 → ZMod 1009) (h : BandW9Norm1858C.mulVec x = 0) :
    BandW9Norm1858Kernel.mulVec (fun i => x (BandW9Norm1858Ix (.inr i))) = x := by
  have hf : BandW9Norm1858Kernel.submatrix (fun i => BandW9Norm1858Ix (.inr i)) id = 1 := by
    ext i j
    simpa only [Matrix.one_apply,Matrix.submatrix_apply,id_eq] using BandW9Norm1858FreeRows i j
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 2) : (BandW9Norm1858L * BandW9Norm1858C) i (BandW9Norm1858Ix j) =
      j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
             (fun q => -BandW9Norm1858Kernel (BandW9Norm1858Ix (.inl i)) q) := by
    cases j with
    | inl j => exact (BandW9Norm1858MatrixMul i (BandW9Norm1858Ix (.inl j))).trans (by simpa only [Matrix.one_apply,Sum.elim_inl] using BandW9Norm1858Pivot i j)
    | inr j => exact (BandW9Norm1858MatrixMul i (BandW9Norm1858Ix (.inr j))).trans (BandW9Norm1858Free i j)
  exact kernel_reconstruct_of_normalized_table1200 BandW9Norm1858C BandW9Norm1858Kernel BandW9Norm1858L BandW9Norm1858Ix hf hn x h

#print axioms BandW9Kernel1858Reconstruct
end RectangularH3.LowDeficit.BAND
