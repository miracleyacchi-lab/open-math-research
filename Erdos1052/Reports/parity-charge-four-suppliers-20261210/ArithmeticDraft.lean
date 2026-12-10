import Mathlib
/- Report-only arithmetic helpers, not compiled or imported. -/
namespace Erdos1052RefinedChargeDraft
theorem three_charges_cap (c e w₁ w₂ w₃ : ℕ)
    (hc : c ≤ 2) (h₁ : w₁ ≤ 15) (h₂ : w₂ ≤ 18) (h₃ : w₃ ≤ 26)
    (h : e = c + w₁ + w₂ + w₃) : e ≤ 61 := by omega
theorem three_charges_large_exponent (c e w₁ w₂ w₃ : ℕ)
    (hc : c ≤ 2) (h₁ : w₁ ≤ 15) (h₂ : w₂ ≤ 18) (h₃ : w₃ ≤ 26)
    (he : 62 ≤ e) : e ≠ c + w₁ + w₂ + w₃ := by omega
theorem low_charge_positive_leaf_gap : (2:ℕ)*5^16-1 > 2^38+1 := by norm_num
#print axioms three_charges_cap
#print axioms three_charges_large_exponent
#print axioms low_charge_positive_leaf_gap
end Erdos1052RefinedChargeDraft
