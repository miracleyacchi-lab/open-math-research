import Mathlib

namespace Erdos1052GlobalBudgetArithmetic

-- Candidate arithmetic lemmas, not kernel checked in the present environment.
theorem geometric_cutoff : (3 : ℚ) / 2 < ((627 : ℚ) / 625) ^ 127 := by
  norm_num

theorem negative_budget_three_ratio :
    ((627 : ℚ) / 625) ^ 24 ≤ ((125 : ℚ) / 128) / (48 / 59) := by
  norm_num

theorem positive_budget_twenty_nine_ratio :
    ((627 : ℚ) / 625) ^ 3 ≤
      ((186264514923095703125 : ℚ) / 147573952589676412928) / (5 / 4) := by
  norm_num

def saving : List (ℕ × ℚ) → ℕ
  | [] => 0
  | x :: xs => x.1 + saving xs

def ratioProduct : List (ℕ × ℚ) → ℚ
  | [] => 1
  | x :: xs => x.2 * ratioProduct xs

theorem product_lower (xs : List (ℕ × ℚ))
    (h : ∀ x ∈ xs, ((627 : ℚ) / 625) ^ x.1 ≤ x.2) :
    ((627 : ℚ) / 625) ^ saving xs ≤ ratioProduct xs := by
  induction xs with
  | nil => simp [saving, ratioProduct]
  | cons x xs ih =>
      rw [saving, ratioProduct, pow_add]
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      exact mul_le_mul hx ht (by positivity) (le_trans (by positivity) hx)

#print axioms geometric_cutoff
#print axioms negative_budget_three_ratio
#print axioms positive_budget_twenty_nine_ratio
#print axioms product_lower

end Erdos1052GlobalBudgetArithmetic
