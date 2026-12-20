import G29LeadingEntryMatrix

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem leading_injective_of_tiles (k : Fin 2) (F : PackedLeadingFactors)
    (hc : ∀ i j, LeadingTileCorrect k F i j) :
    Function.Injective (ordinaryLeading01 k).mulVec := by
  have hm : (ordinaryLeading01 k).submatrix (pivotRowPerm01 k) id =
      leadingLower01 F.L * leadingUpper01 k F.U := by
    apply Matrix.ext
    intro i j
    rw [ordinaryLeading01_permuted_entry, packedLeading_product_entry]
    exact hc i j
  exact leading_injective_of_masked_plu k F.L F.U hm

#print axioms leading_injective_of_tiles
end
end RectangularH3.External.G29
