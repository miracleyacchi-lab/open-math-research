import Mathlib

-- Arithmetic candidate only; not the complete H2 theorem.
theorem beta_cap_of_upper_envelope (T U beta : ℚ)
    (hb : 0 < beta) (hgap : U < T)
    (h : T ≤ U * (1 + 1 / beta)) :
    beta ≤ U / (T - U) := by
  apply (le_div_iff₀ (sub_pos.mpr hgap)).2
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hb)
  have heq : U * (1 + 1 / beta) * beta = U * beta + U := by
    field_simp [ne_of_gt hb] <;> ring
  rw [heq] at hmul
  linarith

#print axioms beta_cap_of_upper_envelope
