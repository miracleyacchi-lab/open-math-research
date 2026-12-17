import ThirdFourNaturalOwners102
import ThirdShortShiftPlan103
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.EarlyTransport46
open scoped Nat BigOperators

theorem third_four_direct_iff106 (b : Nat) :
    thirdLiteralExpected101 4 b (4+b+1)=(4*(2*b+3)) ⌈/⌉ 4 ↔ 8≤b := by
  refine (third_four_trigger_iff102 (b:=b) (by decide : 4≤4)).trans ?_
  have hs : 4*(2*b+3)+4-4*((4*(2*b+3)+4-1)/4)=4 := by omega
  change 84<(4*(2*b+3)+4-4*((4*(2*b+3)+4-1)/4))*(2*4+2*b-1) ↔ _
  rw [hs]
  omega

private theorem four_fin_sum106 (M : Fin 4 → Nat) : (∑ g,M g) = M 0 + M 1 + M 2 + M 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change M 0 + (M 1 + (M 2 + M 3)) = M 0 + M 1 + M 2 + M 3
  omega

theorem four_partition_shift106 (M : Fin 4 → Nat) (i : Fin 4) :
    (M i + M (finRotate 4 i)) +
      (M (thirdRotate102 4 i) + M ((finRotate 4).symm (thirdRotate102 4 i))) = ∑ g, M g := by
  rw [four_fin_sum106]
  fin_cases i
  · change M 0 + M 1 + (M 3 + M 2) = M 0 + M 1 + M 2 + M 3
    omega
  · change M 1 + M 2 + (M 0 + M 3) = M 0 + M 1 + M 2 + M 3
    omega
  · change M 2 + M 3 + (M 1 + M 0) = M 0 + M 1 + M 2 + M 3
    omega
  · change M 3 + M 0 + (M 2 + M 1) = M 0 + M 1 + M 2 + M 3
    omega

/-- The complementary pair of owners gives a receiver width exactly two more
than its donor class in the four-axis cyclic construction. -/
theorem four_receiver_width106 {b : Nat} (M : Fin 4 → Nat)
    (ht : (∑ g,M g)=2*b+3) (i : Fin 4)
    (hi : b≤M i+M (finRotate 4 i)) :
    4+b+1-(M (thirdRotate102 4 i)+M ((finRotate 4).symm (thirdRotate102 4 i))) =
      (M i+M (finRotate 4 i)-b)+2 := by
  have hh := four_partition_shift106 M i
  rw [ht] at hh
  omega

#print axioms third_four_direct_iff106
#print axioms four_receiver_width106
end RectangularH3.EarlyTransport46

