import BandW41Kernel1858Data

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private theorem BandW41Norm1858MatrixMul (i : Fin 17) (j : Fin 17) :
    (BandW41Norm1858L * BandW41Norm1858C) i j = (BandW41Norm1858R i j : ZMod 1009) := by
  have hL (k : Fin 24) : BandW41Norm1858L i k = (BandW41Norm1858A i k : ZMod 1009) := rfl
  have hC (k : Fin 24) : BandW41Norm1858C k j = (BandW41Norm1858B k j : ZMod 1009) := rfl
  exact (Matrix.mul_apply (M:=BandW41Norm1858L) (N:=BandW41Norm1858C) (i:=i) (k:=j)).trans
    (by simpa only [hL,hC] using BandW41Norm1858Exact i j)

attribute [local irreducible] BandW41Norm1858C BandW41Norm1858L BandW41Norm1858Kernel BandW41Norm1858Ix BandW41Norm1858R
theorem BandW41Kernel1858Reconstruct (x : Fin 17 → ZMod 1009) (h : BandW41Norm1858C.mulVec x = 0) :
    BandW41Norm1858Kernel.mulVec (fun i => x (BandW41Norm1858Ix (.inr i))) = x := by
  have hf : BandW41Norm1858Kernel.submatrix (fun i => BandW41Norm1858Ix (.inr i)) id = 1 := by
    ext i j
    simpa only [Matrix.one_apply,Matrix.submatrix_apply,id_eq] using BandW41Norm1858FreeRows i j
  have hn (i : Fin 17) (j : Fin 17 ⊕ Fin 0) : (BandW41Norm1858L * BandW41Norm1858C) i (BandW41Norm1858Ix j) =
      j.elim (fun q => (1 : Matrix (Fin 17) (Fin 17) (ZMod 1009)) i q)
             (fun q => -BandW41Norm1858Kernel (BandW41Norm1858Ix (.inl i)) q) := by
    cases j with
    | inl j => exact (BandW41Norm1858MatrixMul i (BandW41Norm1858Ix (.inl j))).trans (by simpa only [Matrix.one_apply,Sum.elim_inl] using BandW41Norm1858Pivot i j)
    | inr j => exact (BandW41Norm1858MatrixMul i (BandW41Norm1858Ix (.inr j))).trans (BandW41Norm1858Free i j)
  exact kernel_reconstruct_of_normalized_table1200 BandW41Norm1858C BandW41Norm1858Kernel BandW41Norm1858L BandW41Norm1858Ix hf hn x h

#print axioms BandW41Kernel1858Reconstruct
end RectangularH3.LowDeficit.BAND
