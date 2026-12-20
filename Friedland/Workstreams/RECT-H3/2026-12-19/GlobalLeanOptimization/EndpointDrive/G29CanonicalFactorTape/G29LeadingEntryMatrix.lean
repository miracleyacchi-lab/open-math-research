import G29CommonFactorTiles

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem ordinaryLeading01_permuted_entry (k : Fin 2) (i j : Fin 1103) :
    (ordinaryLeading01 k).submatrix (pivotRowPerm01 k) id i j =
      (ordinaryMatrix01 k).submatrix (pivotRowPerm01 k) Fin.castSucc i j := by
  simp only [ordinaryLeading01, Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]

theorem packedLeading_product_entry (k : Fin 2) (F : PackedLeadingFactors)
    (i j : Fin 1103) :
    (leadingLower01 F.L * leadingUpper01 k F.U) i j =
      ∑ t, (leadingLowerNat01 F.L i t : F01)*(leadingUpperNat01 k F.U t j : F01) := by
  rw [Matrix.mul_apply]
  rfl

#print axioms ordinaryLeading01_permuted_entry
#print axioms packedLeading_product_entry
end
end RectangularH3.External.G29
