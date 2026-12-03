import Mathlib

namespace Erdos1052TwoChargeRemainder

-- Uncompiled arithmetic certificates. These are not the original H2.
theorem large_charge : (2 : ℕ)^88 < 5^38 ∧ (5 : ℕ)^38 < 2^89 := by norm_num

theorem half_normalization_gaps :
    (2 : ℚ) / (1 + (4097 : ℚ) / 8388608) > (313 : ℚ) / 160 ∧
    ((5 : ℚ) / 8) / (1 - (4097 : ℚ) / 8388608) < 1 ∧
    ((5 : ℚ) / 2) / (1 + (4097 : ℚ) / 8388608) > 2 := by norm_num

theorem half_interval :
    ((5 : ℚ) / 4) / (1 + (4097 : ℚ) / 8388608) = (2097152 : ℚ) / 1678541 ∧
    ((5 : ℚ) / 4) / (1 - (4097 : ℚ) / 8388608) = (10485760 : ℚ) / 8384511 := by norm_num

#print axioms large_charge
#print axioms half_normalization_gaps
#print axioms half_interval
end Erdos1052TwoChargeRemainder
