import G29Row34Strip115N23Numeric
namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
open RectangularH3.Packet.G29Packed
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

namespace R34B115N23
def col (j : Fin 23) : Fin 1103 := ⟨115+j.val,by omega⟩
private theorem readX : (crossXNat01 0 35)[2]! = x 0 := by decide +kernel
private theorem readY : ∀ j : Fin 23,
    (crossYNat01 0 35)[23+j.val]! = y j := by decide +kernel
private theorem readNat (j : Fin 23) :
    leadingNatEntry01 0 34 (col j) = x 0*y j%1009 := by
  have h := row34_read_strip (p:=2) (q:=23) (by decide) (by decide) (by decide) j
  rw [readX, readY] at h
  exact h

theorem physical (j : Fin 23) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc 34 (col j) =
      ∑ k, (row34FullL k : F01)*(row34FullU ut k j : F01) := by
  apply row34_frozen_of_prefix
  intro j
  have h := zmod_matrix_tile_of_padded_pack (B:=2^31) (p:=1009) (d:=1008) (by decide)
    (fun _ : Fin 1 => row34L) (row34U ut) x y corr
    (fun _ j => (bounds j).1)
    (fun i j => by have hi : i=0 := Subsingleton.elim _ _; subst i; exact (bounds j).2)
    packed 0 j
  rw [readNat, ZMod.natCast_mod, Nat.cast_mul]
  exact h.symm
#print axioms physical
end R34B115N23
end
end RectangularH3.External.G29
