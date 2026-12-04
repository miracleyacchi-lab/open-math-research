import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic capacity bound for the middle-denominator interval in the
    dense-antichain obstruction. This is not a forest or H2 proof. -/
theorem denseAntichain_middle_capacity (m M c n q : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hc : 0 < c)
    (hn : 0 < n) (hq : 0 < q)
    (hlo : n < 2 * M * q) (hhi : q * m < c * n) :
    (q * M / n + 2) * (4 * c * n / (q * m) + 1) <
      21 * c * M / m + 2 := by
  have h₁ : q * M / n < c * M / m := by
    apply (div_lt_div_iff₀ hn hm).2
    nlinarith only [mul_lt_mul_of_pos_right hhi hM]
  have h₂ : 8 * c * n / (q * m) < 16 * c * M / m := by
    apply (div_lt_div_iff₀ (mul_pos hq hm) hm).2
    have hp : 0 < 8 * c * m := mul_pos (mul_pos (by norm_num) hc) hm
    nlinarith only [mul_lt_mul_of_pos_right hlo hp]
  have heq : (q * M / n + 2) * (4 * c * n / (q * m) + 1) =
      4 * c * M / m + q * M / n + 8 * c * n / (q * m) + 2 := by
    field_simp [ne_of_gt hn, ne_of_gt hq, ne_of_gt hm] <;> ring
  rw [heq]
  calc
    4 * c * M / m + q * M / n + 8 * c * n / (q * m) + 2 <
        4 * c * M / m + c * M / m + 16 * c * M / m + 2 :=
      add_lt_add_right (add_lt_add (add_lt_add_left h₁ _) h₂) 2
    _ = 21 * c * M / m + 2 := by ring

/-- The capacity inequality contradicts the dense-antichain threshold. -/
theorem denseAntichain_middle_impossible (m M c n q : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hc : 0 < c)
    (hn : 0 < n) (hq : 0 < q)
    (hlo : n < 2 * M * q) (hhi : q * m < c * n)
    (hdense : 42 * c * M + 4 * m < m * m)
    (hcount : m / 2 ≤ (q * M / n + 2) * (4 * c * n / (q * m) + 1)) : False := by
  have hcap := denseAntichain_middle_capacity m M c n q hm hM hc hn hq hlo hhi
  have hlt : m / 2 < 21 * c * M / m + 2 := lt_of_le_of_lt hcount hcap
  have hp := mul_lt_mul_of_pos_right hlt hm
  have heq : (21 * c * M / m + 2) * m = 21 * c * M + 2 * m := by
    field_simp [ne_of_gt hm]
  rw [heq] at hp
  nlinarith only [hp, hdense]

#print axioms denseAntichain_middle_capacity
#print axioms denseAntichain_middle_impossible

end ResearchVerification.Erdos1052
