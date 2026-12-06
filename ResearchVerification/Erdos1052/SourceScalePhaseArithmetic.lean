import Mathlib

namespace ResearchVerification.Erdos1052.SourceScalePhase

/-- A rational with integer numerator and positive integer denominator cannot
    be strictly nearer to 1 than the inverse denominator unless it equals 1. -/
theorem ratio_rigidity (u v : ℕ) (hv : 0 < v)
    (h : |(u : ℚ) / (v : ℚ) - 1| < 1 / (v : ℚ)) : u = v := by
  have hvq : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
  have he : (u : ℚ) / (v : ℚ) - 1 = ((u : ℚ) - (v : ℚ)) / (v : ℚ) := by
    rw [sub_div, div_self (ne_of_gt hvq)]
  rw [he, abs_div, abs_of_pos hvq] at h
  have hsmall : |(u : ℚ) - (v : ℚ)| < 1 := (div_lt_div_iff_of_pos_right hvq).mp h
  have hb := abs_lt.mp hsmall
  have h1 : u < v + 1 := by
    exact_mod_cast (show (u : ℚ) < (v : ℚ) + 1 by linarith [hb.2])
  have h2 : v < u + 1 := by
    exact_mod_cast (show (v : ℚ) < (u : ℚ) + 1 by linarith [hb.1])
  omega

/-- The exact cut-residue identity after two equal-phase cuts have a common
    ordinary root product and the appropriate own-charge ratio. -/
theorem normalized_shift_eq (A B S T R J K : ℤ)
    (h1 : A + J = S * R) (h2 : B + K = T * R)
    (h3 : S * B = T * A) : J * B = K * A := by
  linear_combination B * h1 - A * h2 + R * h3

/-- A cross-factor bound for four nonnegative corrections. -/
theorem four_error_numerator (a b c d t : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hat : a ≤ t) (hbt : b ≤ t) (hct : c ≤ t) (hdt : d ≤ t)
    (ht : t ≤ 1) : |(1+a)*(1+b)-(1+c)*(1+d)| ≤ 3*t := by
  have ht0 : 0 ≤ t := le_trans ha hat
  have ht2 : t*t ≤ t := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
  have hab : a*b ≤ t*t := mul_le_mul hat hbt hb ht0
  have hcd : c*d ≤ t*t := mul_le_mul hct hdt hd ht0
  have hab0 : 0 ≤ a*b := mul_nonneg ha hb
  have hcd0 : 0 ≤ c*d := mul_nonneg hc hd
  apply abs_le.mpr
  constructor <;> nlinarith

#print axioms ratio_rigidity
#print axioms normalized_shift_eq
#print axioms four_error_numerator

end ResearchVerification.Erdos1052.SourceScalePhase
