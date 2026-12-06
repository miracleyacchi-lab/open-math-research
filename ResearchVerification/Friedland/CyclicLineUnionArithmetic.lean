import Mathlib

namespace ResearchVerification.Friedland

/-- The cyclic averaging inequality and a sufficient total budget imply every
    matroid-union cut. This verifies arithmetic only, not geometric realizability. -/
theorem cyclicLineUnionCut (n t R s f : ℕ) (hn : 0 < n)
    (havg : R * s ≤ n * f) (hbudget : n ≤ t * R) : s ≤ t * f := by
  have h₁ := Nat.mul_le_mul_right s hbudget
  have h₂ := Nat.mul_le_mul_left t havg
  have h₃ : n * s ≤ n * (t * f) := by
    calc
      n * s ≤ (t * R) * s := h₁
      _ = t * (R * s) := Nat.mul_assoc _ _ _
      _ ≤ t * (n * f) := h₂
      _ = n * (t * f) := by ring
  by_contra! h
  have h₄ := Nat.mul_lt_mul_of_pos_left h hn
  exact (not_lt_of_ge h₃) h₄

/-- The two-mark budget for the explicit unbounded family. -/
theorem cyclicLineTwoMarkFamily (q : ℕ) (hq : 10 ≤ q) :
    5*q-7 ≤ 2 * ((5*q-4)/2) ∧ 2*(2*q+1) < 5*q-7 := by
  omega

#print axioms cyclicLineUnionCut
#print axioms cyclicLineTwoMarkFamily

end ResearchVerification.Friedland
