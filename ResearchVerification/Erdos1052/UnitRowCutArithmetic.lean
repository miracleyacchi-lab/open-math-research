import Mathlib

namespace ResearchVerification.Erdos1052.UnitRowCut

/-- A genuine merge decreases the number of available frontier roots. -/
theorem merge_decreases (before after arity : ℕ)
    (ha : 2 ≤ arity) (h : after + arity = before + 1) :
    after < before := by
  omega

/-- A ratio with even numerator and odd denominator cannot equal an odd/odd ratio. -/
theorem even_odd_cross_ne (a b c d : ℕ) :
    2 * a * (2 * b + 1) ≠ (2 * c + 1) * (2 * d + 1) := by
  intro h
  have hl : 2 * a * (2 * b + 1) = 2 * (a * (2 * b + 1)) := by ring
  have hr : (2 * c + 1) * (2 * d + 1) = 2 * (2 * c * d + c + d) + 1 := by ring
  rw [hl, hr] at h
  omega

/-- When the other source is large, the gap from 2 dominates its correction. -/
theorem large_source_gap (A D N : ℕ) (hd : 0 < D)
    (ha : A < 2 * D) (hn : 4 * D ≤ N) :
    (1 : ℚ) / (2 * D) < 2 * (N : ℚ) / (N + 1) - (A : ℚ) / D := by
  have dpos : (0 : ℚ) < D := by exact_mod_cast hd
  have npos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
  have ha' : (A : ℚ) + 1 ≤ 2 * (D : ℚ) := by
    exact_mod_cast (show A + 1 ≤ 2 * D by omega)
  have hn' : 4 * (D : ℚ) ≤ N := by exact_mod_cast hn
  have h1 : (1 : ℚ) / D ≤ 2 - (A : ℚ) / D := by
    calc
      (1 : ℚ) / D ≤ (2 * (D : ℚ) - A) / D :=
        div_le_div_of_nonneg_right (by linarith) dpos.le
      _ = 2 - (A : ℚ) / D := by
        rw [sub_div, mul_div_assoc, div_self (ne_of_gt dpos), mul_one]
  have h2 : (2 : ℚ) / ((N : ℚ) + 1) < 1 / (2 * (D : ℚ)) := by
    apply (div_lt_div_iff₀ npos (by positivity : (0 : ℚ) < 2 * (D : ℚ))).2
    linarith
  have h3 : (1 : ℚ) / D = 2 * (1 / (2 * (D : ℚ))) := by
    rw [← mul_div_assoc, mul_one]
    apply (div_eq_div_iff (ne_of_gt dpos) (by positivity : (2 * (D : ℚ)) ≠ 0)).2
    ring
  have hnum : 2 * (N : ℚ) = 2 * ((N : ℚ) + 1) - 2 := by ring
  have h4 : 2 * (N : ℚ) / ((N : ℚ) + 1) = 2 - 2 / ((N : ℚ) + 1) := by
    rw [hnum, sub_div, mul_div_assoc, div_self (ne_of_gt npos), mul_one]
  rw [h4]
  rw [h3] at h1
  linarith

end ResearchVerification.Erdos1052.UnitRowCut

#print axioms ResearchVerification.Erdos1052.UnitRowCut.merge_decreases
#print axioms ResearchVerification.Erdos1052.UnitRowCut.even_odd_cross_ne
#print axioms ResearchVerification.Erdos1052.UnitRowCut.large_source_gap
