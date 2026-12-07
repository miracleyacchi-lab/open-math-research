import Mathlib

namespace ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic

-- Arithmetic endpoints, not the full forest argument or Bang--Zsigmondy.
theorem prod_mod8_one (xs : List ℕ)
    (h : ∀ x ∈ xs, x % 8 = 1) : xs.prod % 8 = 1 := by
  induction xs with
  | nil => norm_num
  | cons x xs ih =>
      have hx : x % 8 = 1 := h x (by simp)
      have ht : ∀ y ∈ xs, y % 8 = 1 := by
        intro y hy
        exact h y (by simp [hy])
      rw [List.prod_cons, Nat.mul_mod, hx, ih ht] <;> norm_num

theorem packet_mod8_witness (xs : List ℕ)
    (h : ∀ x ∈ xs, x % 8 = 1 ∨ x % 8 = 3)
    (hp : xs.prod % 8 = 3) : ∃ x ∈ xs, x % 8 = 3 := by
  by_contra hn
  have h1 : ∀ x ∈ xs, x % 8 = 1 := by
    intro x hx
    rcases h x hx with hleft | hright
    · exact hleft
    · exact False.elim (hn ⟨x, hx, hright⟩)
  have he := prod_mod8_one xs h1
  omega

theorem residual_budget (X r s k : ℕ)
    (h : 2^r - 1 + s + (k+1)/2 ≤ X) :
    k ≤ 2 * (X + 1 - 2^r - s) := by
  have hp : 0 < (2 : ℕ)^r := by positivity
  omega

theorem saturation (X r s k : ℕ)
    (h : 2^r - 1 + s + (k+1)/2 ≤ X)
    (hx : X = 2^r - 1) : s = 0 ∧ k = 0 := by
  omega

end ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic

#print axioms ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic.prod_mod8_one
#print axioms ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic.packet_mod8_witness
#print axioms ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic.residual_budget
#print axioms ResearchVerification.Erdos1052.FermatIndexBudgetArithmetic.saturation
