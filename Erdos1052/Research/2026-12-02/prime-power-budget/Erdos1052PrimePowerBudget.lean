import Mathlib

/- Arithmetic candidates only; no kernel execution in this runtime. -/
namespace Erdos1052PrimePowerBudget

theorem pure_cap_lt : (767725404160 : ℚ) / 576249850323 < 4 / 3 := by
  norm_num

theorem pure_path_seven_cases :
    (128 : ℚ) / 111 < 45760 / 36771 ∧
    (152 : ℚ) / 123 < 45760 / 36771 := by
  norm_num

theorem pure_path_thirty_one_cases :
    (28 : ℚ) / 27 < 256 / 243 ∧
    (224 : ℚ) / 213 < 256 / 243 := by
  norm_num

theorem odd_squarefree_gap : (95 : ℚ) / 64 > 4 / 3 := by
  norm_num

#print axioms pure_cap_lt
#print axioms pure_path_seven_cases
#print axioms pure_path_thirty_one_cases
#print axioms odd_squarefree_gap
end Erdos1052PrimePowerBudget
