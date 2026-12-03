import Mathlib

/-! Uncompiled arithmetic candidates only. No new axiom or sorry.
The exact forest, language injection and asymptotics remain a paper proof. -/
namespace Erdos1052FiveDigitArithmetic

theorem good_parity_of_product (h t : ℕ)
    (heq : (2 : ZMod 3)^h * (5 : ZMod 3)^t = 2) :
    (h + t) % 2 = 1 := by
  have h5 : (5 : ZMod 3) = 2 := by decide
  rw [h5, ← pow_add] at heq
  by_contra hbad
  have hzero : (h + t) % 2 = 0 := by omega
  have hsum : h + t = 2 * ((h + t) / 2) := by omega
  rw [hsum, pow_mul] at heq
  have hh : (2 : ZMod 3)^2 = 1 := by decide
  rw [hh, one_pow] at heq
  exact (by decide : (1 : ZMod 3) ≠ 2) heq

theorem good_series_value :
    (23/40 : ℚ) * (1 + (23/40 : ℚ)*(1/5 : ℚ)) /
      ((1-(23/40 : ℚ)^2)*(1-(1/5 : ℚ)^2)) = 25645/25704 := by norm_num

theorem bad_series_value :
    (23/40 : ℚ) * ((23/40 : ℚ)+(1/5 : ℚ)) /
      ((1-(23/40 : ℚ)^2)*(1-(1/5 : ℚ)^2)) = 17825/25704 := by norm_num

theorem saving_at_one_twelfth : 5 * (20 : ℕ)^12 < 23^12 := by norm_num

#print axioms good_parity_of_product
#print axioms good_series_value
#print axioms bad_series_value
#print axioms saving_at_one_twelfth
end Erdos1052FiveDigitArithmetic
