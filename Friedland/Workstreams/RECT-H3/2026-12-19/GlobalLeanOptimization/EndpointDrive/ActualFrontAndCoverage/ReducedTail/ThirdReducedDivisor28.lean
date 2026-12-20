import CenteredDivisibleReduce

namespace RectangularH3.LowDeficit.ThirdReducedTail

def recordedDivisorTail : List (Nat × Nat × Nat) := [
  (13, 54, 216),
  (13, 55, 220),
  (14, 15, 99),
  (14, 36, 176),
  (14, 60, 264),
  (15, 39, 208),
  (16, 49, 273),
  (17, 21, 168),
  (17, 45, 280),
  (17, 52, 312),
  (18, 20, 180),
  (18, 56, 360),
  (20, 54, 408),
  (20, 63, 459),
  (21, 57, 456),
  (22, 25, 285),
  (22, 28, 304),
  (23, 63, 560),
  (26, 30, 414),
  (27, 35, 480),
  (32, 42, 696),
  (34, 40, 744),
  (37, 49, 952),
  (38, 45, 945),
  (42, 50, 1170),
  (46, 55, 1419),
  (47, 63, 1584),
  (50, 60, 1692)
]

def admissible (q : Nat × Nat × Nat) : Bool :=
  let (a,b,c) := q
  decide (4 ≤ a ∧ a ≤ b ∧ b < c ∧ c < (a-1)*(b-1) ∧ L a b ≤ c ∧
    (a ∣ expected a b c ∨ b ∣ expected a b c))

theorem recordedDivisorTail_ok : recordedDivisorTail.all admissible = true := by
  decide +kernel

theorem grid_of_mem_recorded_divisor_tail {a b c : Nat}
    (h : (a,b,c) ∈ recordedDivisorTail) : GridSpan a b c (expected a b c) := by
  have hc := List.all_eq_true.mp recordedDivisorTail_ok (a,b,c) h
  have hh : 4 ≤ a ∧ a ≤ b ∧ b < c ∧ c < (a-1)*(b-1) ∧ L a b ≤ c ∧
    (a ∣ expected a b c ∨ b ∣ expected a b c) := of_decide_eq_true hc
  exact Centered.grid_without_masks_if_divisible ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    hh.2.2.2.2.1 hh.2.2.2.2.2

#print axioms grid_of_mem_recorded_divisor_tail
end RectangularH3.LowDeficit.ThirdReducedTail
