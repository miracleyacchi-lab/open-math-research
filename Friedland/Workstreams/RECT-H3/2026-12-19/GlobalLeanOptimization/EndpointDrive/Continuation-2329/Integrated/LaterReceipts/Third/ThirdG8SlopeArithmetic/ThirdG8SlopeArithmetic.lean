import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

namespace RectangularH3.ThirdG9

/-- The nonflat branch of the exact G8 complete-rectangle slope. The floor
is an actual natural quotient: floor(k²/4) is not replaced by k²/4. -/
def g8NonflatSlope (m k : ℕ) : ℚ :=
  (((k : ℚ)-1)*(m : ℚ) - (↑(k*k/4) : ℚ)) / ((m : ℚ)*((m : ℚ)-1))

theorem g8_nonflat_compare {m k : ℕ} (hm : 2≤m) (hk : 1≤k) (h : k≤2*m) :
    g8NonflatSlope (m+1) k ≤ g8NonflatSlope m k := by
  unfold g8NonflatSlope
  push_cast
  have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hQ : (k : ℚ) ≤ 2*(m : ℚ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))]
  have hmargin : 0≤((k : ℚ)-1)*((m : ℚ)+1)-2*(↑(k*k/4) : ℚ) := by
    by_cases h1 : k=1
    · subst k
      norm_num
    have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast (show 2≤k by omega)
    have hf : (4 : ℚ)*(↑(k*k/4) : ℚ) ≤ (k : ℚ)*(k : ℚ) := by
      exact_mod_cast Nat.mul_div_le (k*k) 4
    have hmarg := mul_nonneg (show 0≤(k : ℚ)-1 by linarith) (sub_nonneg.mpr hQ)
    nlinarith only [hkQ,hf,hmarg]
  have hn := mul_nonneg (show 0≤(m : ℚ) by positivity) hmargin
  nlinarith only [hn]

#print axioms g8_nonflat_compare
end RectangularH3.ThirdG9
