import Mathlib

/-! Research-only candidates, not kernel-checked in the current environment.
These are cleared rational inequalities, not the forest or H2 theorem. -/
namespace Erdos1052OneBudgetArithmetic

theorem negative_one_budget_gap (R : ℚ)
    (hlo : (59 : ℚ) / 75 ≤ R) (hhi : R ≤ (48 : ℚ) / 59) :
    (5 : ℚ) / 8 < R ∧ (3 : ℚ) / 2 * R < (5 : ℚ) / 4 := by
  constructor <;> linarith

theorem positive_envelope_lower_cleared (x : ℚ) (hx : 64 ≤ x) :
    (9 : ℚ) / 10 * (15 * x) < 14 * x - 1 := by
  linarith

theorem positive_envelope_upper_cleared (x : ℚ) (hx : 64 ≤ x) :
    16 * x < (11 : ℚ) / 10 * (15 * x - 1) := by
  linarith

theorem absent_leaves_gap_cleared (x : ℚ) (hx : 64 ≤ x) :
    11 * x < (9 : ℚ) / 10 * (15 * x - 11) := by
  linarith

theorem collision_coefficient : (11 : ℚ) / 10 < 1 / 2 + 4 / 5 := by
  norm_num

#print axioms negative_one_budget_gap
#print axioms positive_envelope_lower_cleared
#print axioms positive_envelope_upper_cleared
#print axioms absent_leaves_gap_cleared
#print axioms collision_coefficient
end Erdos1052OneBudgetArithmetic
