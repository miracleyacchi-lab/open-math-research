import G29CommonFactorData
import G29SquareMaskedPLU

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem packedLower_mask_eq (F : PackedLeadingFactors) (i t : Fin 1103)
    (hL : F.lowerRow i < 2^(10*(i.val+1))) (dL : F.L i i = 1) :
    leadingLowerNat01 F.L i t = F.L i t := by
  by_cases hti : t < i
  · simp [leadingLowerNat01, hti]
  by_cases he : i = t
  · subst t
    simp [leadingLowerNat01, dL]
  have hv : i.val+1 ≤ t.val := by
    have ht : ¬ t.val < i.val := hti
    have hn : i.val ≠ t.val := fun e => he (Fin.ext e)
    omega
  simp [leadingLowerNat01, hti, he, PackedLeadingFactors.L,
    packedLeadingDigit_eq_zero hL hv]

theorem packedUpper_mask_eq (k : Fin 2) (F : PackedLeadingFactors) (t j : Fin 1103)
    (hU : F.upperCol j < 2^(10*(j.val+1))) (dU : F.U j j = pivotDiag01 k j) :
    leadingUpperNat01 k F.U t j = F.U t j := by
  by_cases htj : t < j
  · simp [leadingUpperNat01, htj]
  by_cases he : t = j
  · subst t
    simp [leadingUpperNat01, dU]
  have hv : j.val+1 ≤ t.val := by
    have ht : ¬ t.val < j.val := htj
    have hn : t.val ≠ j.val := fun e => he (Fin.ext e)
    omega
  simp [leadingUpperNat01, htj, he, PackedLeadingFactors.U,
    packedLeadingDigit_eq_zero hU hv]

#print axioms packedLower_mask_eq
#print axioms packedUpper_mask_eq
end
end RectangularH3.External.G29
