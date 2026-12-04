import Std

namespace Erdos1052.MeshRepair

/-- Demoting a 3 mod 8 prime from a cube to a square takes its binary
cost from exactly two to exactly one. -/
theorem cube_square_cost (p : Nat) (hp : p % 8 = 3) :
    (p^3 + 1) % 8 = 4 ∧ (p^2 + 1) % 4 = 2 := by
  have small : p % 4 = 3 := by omega
  constructor
  · rw [Nat.add_mod, Nat.pow_mod]; simp [hp]
  · rw [Nat.add_mod, Nat.pow_mod]; simp [small]

/-- All positive exponents (and even exponent zero) have the same dyadic
cost at a base congruent to 1 mod 4. -/
theorem fixed_cost (p t : Nat) (hp : p % 4 = 1) :
    (p^t+1) % 4 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod]
  simp [hp]

theorem demote_ratio (p t : Nat) :
    (p^(t+1) + p) = p * (p^t + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p (p^t), Nat.pow_succ]

/-- Exact fully closed sample at a=9, including the binary output 513.
The displayed factors are the complete prime-power blocks defining N. -/
private def blocks : List Nat := [2^9,3^2,5,7,11,13,19]
private def supply : Nat := (blocks.map (· + 1)).prod
private def rad : Nat := 2*3*5*7*11*13*19
theorem finite_support_example :
    (blocks.all (fun b => decide (b+1 ∣ rad^6))) = true ∧
    supply % 2048 = 1024 ∧
    1888 * blocks.prod < 1000 * supply ∧
    1000 * supply < 1889 * blocks.prod := by
  decide +kernel

#print axioms cube_square_cost
#print axioms fixed_cost
#print axioms demote_ratio
#print axioms finite_support_example
end Erdos1052.MeshRepair
