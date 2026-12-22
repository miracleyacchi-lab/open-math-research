import BandW10Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem BandW10Norm1858MatrixMul (i : Fin 24) (j : Fin 24) :
    (BandW10Norm1858L * BandW10Norm1858C) i j = (BandW10Norm1858R i j : ZMod 1009) := by
  have hL (k : Fin 24) : BandW10Norm1858L i k = (BandW10Norm1858A i k : ZMod 1009) := rfl
  have hC (k : Fin 24) : BandW10Norm1858C k j = (BandW10Norm1858B k j : ZMod 1009) := rfl
  exact (Matrix.mul_apply (M:=BandW10Norm1858L) (N:=BandW10Norm1858C) (i:=i) (k:=j)).trans
    (by simpa only [hL,hC] using BandW10Norm1858Exact i j)

attribute [local irreducible] BandW10Norm1858C BandW10Norm1858L BandW10Norm1858Kernel BandW10Norm1858Ix BandW10Norm1858R
theorem BandW10Kernel1858Reconstruct (x : Fin 24 → ZMod 1009) (h : BandW10Norm1858C.mulVec x = 0) :
    BandW10Norm1858Kernel.mulVec (fun i => x (BandW10Norm1858Ix (.inr i))) = x := by
  have hf : BandW10Norm1858Kernel.submatrix (fun i => BandW10Norm1858Ix (.inr i)) id = 1 := by
    ext i j
    simpa only [Matrix.one_apply,Matrix.submatrix_apply,id_eq] using BandW10Norm1858FreeRows i j
  have hn (i : Fin 24) (j : Fin 24 ⊕ Fin 0) : (BandW10Norm1858L * BandW10Norm1858C) i (BandW10Norm1858Ix j) =
      j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
             (fun q => -BandW10Norm1858Kernel (BandW10Norm1858Ix (.inl i)) q) := by
    cases j with
    | inl j => exact (BandW10Norm1858MatrixMul i (BandW10Norm1858Ix (.inl j))).trans (by simpa only [Matrix.one_apply,Sum.elim_inl] using BandW10Norm1858Pivot i j)
    | inr j => exact (BandW10Norm1858MatrixMul i (BandW10Norm1858Ix (.inr j))).trans (BandW10Norm1858Free i j)
  exact kernel_reconstruct_of_normalized_table1200 BandW10Norm1858C BandW10Norm1858Kernel BandW10Norm1858L BandW10Norm1858Ix hf hn x h

#print axioms BandW10Kernel1858Reconstruct
end RectangularH3.LowDeficit.BAND
