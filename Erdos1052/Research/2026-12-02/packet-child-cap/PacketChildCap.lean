import Mathlib

/-! Arithmetic core candidate for the prime-power packet bound.
Uncompiled here; does not formalize the cyclotomic or H2 argument. -/

theorem packet_child_core (Q d c A B l : ℝ)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hl : 0 < l)
    (hB : 5 ≤ B) (hA : A ≤ 5 * B) (hlB : B ≤ l + 1)
    (heq : Q * l + 1 = c * d * A) : 4 * Q < 25 * c * d := by
  have h1 : 4 * B ≤ 5 * l := by linarith
  have h2 : 4 * A ≤ 25 * l := by linarith
  have h3 : 0 ≤ c * d := mul_nonneg hc hd
  have h4 : (4 * Q) * l < (25 * c * d) * l := by
    calc
      (4 * Q) * l = 4 * (Q * l) := by ring
      _ < 4 * (c * d * A) := by linarith
      _ = (4 * A) * (c * d) := by ring
      _ ≤ (25 * l) * (c * d) := mul_le_mul_of_nonneg_right h2 h3
      _ = (25 * c * d) * l := by ring
  exact (mul_lt_mul_right hl).mp h4

#print axioms packet_child_core
