import Mathlib

namespace Erdos1052PacketGap

/-!
Arithmetic bridge candidates for the one-charge packet and pure-half gap.
These are auxiliary declarations, not the original H2. Forest coverage and the
connection to the pinned parent are still to be formalized. This file has not
been compiled in the research environment.
-/

theorem signed_half_identity (x y : ℤ) (hy : y ^ 2 = 2 * x) :
    (x - y + 1) * (x + y + 1) = x ^ 2 + 1 := by
  calc
    (x - y + 1) * (x + y + 1) = (x + 1) ^ 2 - y ^ 2 := by ring
    _ = x ^ 2 + 1 := by rw [hy]; ring

theorem normalized_one_charge_interval (f q : ℚ) (hf : 0 ≤ f)
    (hql : 1 - (32769 : ℚ) / 536870912 ≤ q)
    (hqu : q ≤ 1 + (32769 : ℚ) / 536870912)
    (hprod : f * q = (5 : ℚ) / 4) :
    (12499 : ℚ) / 10000 ≤ f ∧ f ≤ (12501 : ℚ) / 10000 := by
  constructor
  · by_contra h
    have hf' : f < (12499 : ℚ) / 10000 := lt_of_not_ge h
    have hh : f * q ≤ f * (1 + (32769 : ℚ) / 536870912) :=
      mul_le_mul_of_nonneg_left hqu hf
    have hh' : f * (1 + (32769 : ℚ) / 536870912) <
        ((12499 : ℚ) / 10000) * (1 + (32769 : ℚ) / 536870912) :=
      mul_lt_mul_of_pos_right hf' (by norm_num)
    have hc : ((12499 : ℚ) / 10000) * (1 + (32769 : ℚ) / 536870912) <
        (5 : ℚ) / 4 := by norm_num
    exact (not_lt_of_ge (le_of_eq hprod.symm)) (lt_trans (lt_of_le_of_lt hh hh') hc)
  · by_contra h
    have hf' : (12501 : ℚ) / 10000 < f := lt_of_not_ge h
    have hh : f * (1 - (32769 : ℚ) / 536870912) ≤ f * q :=
      mul_le_mul_of_nonneg_left hql hf
    have hh' : ((12501 : ℚ) / 10000) * (1 - (32769 : ℚ) / 536870912) <
        f * (1 - (32769 : ℚ) / 536870912) :=
      mul_lt_mul_of_pos_right hf' (by norm_num)
    have hc : (5 : ℚ) / 4 < ((12501 : ℚ) / 10000) *
        (1 - (32769 : ℚ) / 536870912) := by norm_num
    exact (not_lt_of_ge (le_of_eq hprod)) (lt_of_lt_of_le (lt_trans hc hh') hh)

theorem complement_gap_arithmetic (f g : ℚ)
    (hf : f ≤ (12501 : ℚ) / 10000) (hg0 : 0 ≤ g)
    (hg : g ≤ (159 : ℚ) / 100)
    (hbalance : (2 : ℚ) * 2^14 * 5^41 / ((2^14 + 1) * (5^41 + 1)) ≤ f * g) :
    False := by
  have h₁ : f * g ≤ ((12501 : ℚ) / 10000) * g :=
    mul_le_mul_of_nonneg_right hf hg0
  have h₂ : ((12501 : ℚ) / 10000) * g ≤ ((12501 : ℚ) / 10000) * ((159 : ℚ) / 100) :=
    mul_le_mul_of_nonneg_left hg (by norm_num)
  have h₃ : ((12501 : ℚ) / 10000) * ((159 : ℚ) / 100) <
      (2 : ℚ) * 2^14 * 5^41 / ((2^14 + 1) * (5^41 + 1)) := by norm_num
  exact (not_lt_of_ge hbalance) (lt_of_le_of_lt (le_trans h₁ h₂) h₃)

theorem exact_certificate_constants :
    (263979439227360 : ℚ) / 211206790494491 < (12499 : ℚ) / 10000 ∧
    (12501 : ℚ) / 10000 < (1310720 : ℚ) / 1047877 ∧
    (1518550397747200000000000000000000 : ℚ) / 955977618469425323803673794893873 <
      (159 : ℚ) / 100 := by norm_num

theorem pure_half_constants :
    (3147264 : ℚ) / 2527433 < (655360 : ℚ) / 525313 ∧
    (655360 : ℚ) / 523263 < (16384 : ℚ) / 13081 ∧
    ((274877906944 : ℚ) / 190203311025) * (1 + (1025 : ℚ) / 524288) <
      (25 : ℚ) / 16 ∧
    ((313 : ℚ) / 160) * (1 + (1025 : ℚ) / 524288) < 2 := by norm_num

theorem small_twenty_two_ratios :
    (42336256 : ℚ) / 26288093 < (1024 : ℚ) / 625 * 5^41 / (5^41 + 1) ∧
    (5120 : ℚ) / 3443 < (1024 : ℚ) / 625 * 5^41 / (5^41 + 1) := by norm_num

#print axioms signed_half_identity
#print axioms normalized_one_charge_interval
#print axioms complement_gap_arithmetic
#print axioms exact_certificate_constants
#print axioms pure_half_constants
#print axioms small_twenty_two_ratios
end Erdos1052PacketGap
