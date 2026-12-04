import Std

namespace Erdos1052.MovingWordBudget

/-- A residual row, including an empty product at a terminal, cannot
    decrease the product of its children. -/
theorem residualLower (t children top : Nat) (ht : 2 ≤ t)
    (rule : top + 1 = t * children) : children ≤ top := by
  have h := Nat.mul_le_mul_right children ht
  omega

/-- A collapsed word costs at most a factor 3/2 relative to its
    homogeneous multiplier. Its bottom child is a genuine ordinary row. -/
theorem wordLower (M A child top : Nat) (hA : A < M) (hc : 3 ≤ child)
    (rule : top + A = M * child) : 2 * M * child ≤ 3 * top := by
  have h₁ : 3 * A ≤ 3 * M := Nat.mul_le_mul_left 3 (Nat.le_of_lt hA)
  have h₂ : 3 * M ≤ M * child := by
    simpa [Nat.mul_comm 3 M] using Nat.mul_le_mul_left M hc
  rw [Nat.mul_assoc]
  omega

/-- A product of roots, parameterized by its numerical value and the number
    of nonoverlapping word slots in its complete subtree. -/
inductive Certified (M : Nat) : Nat → Nat → Prop where
  | one : Certified M 1 0
  | combine {a b k l} : Certified M a k → Certified M b l →
      Certified M (a * b) (k + l)
  | residual {a b k} : Certified M a k → a ≤ b → Certified M b k
  | slot {a b k} : Certified M a k → 2 * M * a ≤ 3 * b →
      Certified M b (k + 1)

/-- The complete source product has the rational lower bound (2M/3)^k
    independently of the number of residual rows and all forks. -/
theorem sourceLower {M p k : Nat} (cert : Certified M p k) :
    (2 * M)^k ≤ 3^k * p := by
  induction cert with
  | one => simp
  | @combine a b k l _ _ ha hb =>
    rw [Nat.pow_add, Nat.pow_add]
    calc
      (2*M)^k * (2*M)^l ≤ (3^k*a)*(3^l*b) := Nat.mul_le_mul ha hb
      _ = (3^k*3^l)*(a*b) := by ac_rfl
  | @residual a b k _ h ih =>
    exact Nat.le_trans ih (Nat.mul_le_mul_left (3^k) h)
  | @slot a b k _ h ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      (2*M)^k * (2*M) ≤ (3^k*a)*(2*M) := Nat.mul_le_mul_right (2*M) ih
      _ = 3^k*(2*M*a) := by ac_rfl
      _ ≤ 3^k*(3*b) := Nat.mul_le_mul_left (3^k) h
      _ = 3^k*3*b := by ac_rfl

#print axioms residualLower
#print axioms wordLower
#print axioms sourceLower

end Erdos1052.MovingWordBudget
