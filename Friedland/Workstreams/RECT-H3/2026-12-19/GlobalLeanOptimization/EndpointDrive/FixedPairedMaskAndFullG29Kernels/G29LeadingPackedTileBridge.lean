import G29LeadingPermutedReadback
import G29PackedMatrixTile
namespace RectangularH3.External.G29
noncomputable section
open RectangularH3.Packet.G29Packed
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 16000

/-- Verify a tile of P*A = L*U. The residue input is required to be the
actual leading bank entry; the factor functions may be shared across tiles. -/
theorem leading_tile_of_exact_pack
    (k : Fin 2) {m n B : Nat} (hB : 0 < B)
    (ri : Fin m → Fin 1103) (cj : Fin n → Fin 1103)
    (l u : Fin 1103 → Fin 1103 → Nat)
    (r c : Fin m → Fin n → Nat)
    (hread : ∀ i j, leadingNatEntry01 k (ri i) (cj j) = r i j)
    (hraw : ∀ i j, (∑ t, l (ri i) t * u t (cj j)) < B)
    (hfit : ∀ i j, r i j + 1009*c i j < B)
    (hpack : (∑ t : Fin 1103,
        pack (B^n) (List.ofFn fun i => l (ri i) t) *
          pack B (List.ofFn fun j => u t (cj j))) =
       packRows B r + 1009*packRows B c) :
    ∀ i j, (ordinaryMatrix01 k).submatrix (pivotRowPerm01 k) Fin.castSucc (ri i) (cj j) =
      ((Matrix.of (fun i t => (l i t : F01))) *
        (Matrix.of (fun t j => (u t j : F01)))) (ri i) (cj j) := by
  intro i j
  have hh := zmod_matrix_tile_of_exact_pack hB
    (fun i t => l (ri i) t) (fun t j => u t (cj j)) r c hraw hfit hpack i j
  rw [leadingPermuted_readback01, hread, Matrix.mul_apply]
  exact hh.symm
#print axioms leading_tile_of_exact_pack
end
end RectangularH3.External.G29
