import G29LeadingNatReadback
namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 12000

def leadingNatEntry01 (k : Fin 2) (i j : Fin 1103) : Nat :=
  ordinaryNatEntry01 k (pivotRowPerm01 k i) j.castSucc

theorem leadingPermuted_readback01 (k : Fin 2) (i j : Fin 1103) :
    (ordinaryMatrix01 k).submatrix (pivotRowPerm01 k) Fin.castSucc i j =
      (leadingNatEntry01 k i j : F01) := by
  rw [Matrix.submatrix_apply]
  exact ordinaryNatEntry01_eq k (pivotRowPerm01 k i) j.castSucc

#print axioms leadingPermuted_readback01
end
end RectangularH3.External.G29
