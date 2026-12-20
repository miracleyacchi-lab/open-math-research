import G29CommonFactorMasks
namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def LeadingTileCorrect (k : Fin 2) (F : PackedLeadingFactors)
    (i j : Fin 1103) : Prop :=
  (ordinaryMatrix01 k).submatrix (pivotRowPerm01 k) Fin.castSucc i j =
    ∑ t, (leadingLowerNat01 F.L i t : F01)*(leadingUpperNat01 k F.U t j : F01)

/-- Check just support and the two diagonal digits of each referenced slice
to use a raw packed equality in the masked triangular end theorem. -/
theorem leading_tile_of_raw_factor_eq (k : Fin 2) (F : PackedLeadingFactors)
    (i j : Fin 1103)
    (hL : F.lowerRow i < 2^(10*(i.val+1))) (dL : F.L i i = 1)
    (hU : F.upperCol j < 2^(10*(j.val+1))) (dU : F.U j j = pivotDiag01 k j)
    (h : (ordinaryMatrix01 k).submatrix (pivotRowPerm01 k) Fin.castSucc i j =
      ∑ t, (F.L i t : F01)*(F.U t j : F01)) : LeadingTileCorrect k F i j := by
  unfold LeadingTileCorrect
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  rw [packedLower_mask_eq F i t hL dL, packedUpper_mask_eq k F t j hU dU]

#print axioms leading_tile_of_raw_factor_eq
end
end RectangularH3.External.G29
