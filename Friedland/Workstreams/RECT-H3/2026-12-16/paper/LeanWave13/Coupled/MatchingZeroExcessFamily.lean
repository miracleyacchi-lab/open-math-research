import MatchingZeroExcess
import MatchingZeroBudget
import ExactMatchingBudget

namespace RectangularH3.Boundary.Matching

/-- Exact case-three paper gate carried all the way to a bounded-grid
integer witness, for all parameters satisfying its zero-excess condition. -/
theorem grid_of_exact_donor_budget {a b c r t q d : ℕ}
    (h : MatchingCaseThree.ExactDonorBudget a b c r t q d) :
    GridSpan a b c r := by
  have hN : t+q*t=(q+1)*t := by ring
  have hC : t+q*t≤c := by rw [hN]; exact h.room_third
  have hR : t+q*t≤r := by
    rw [hN]
    exact (Nat.mul_le_mul_right t (Nat.succ_le_of_lt h.q_bound)).trans h.marks
  exact zero_excess_grid_first_axis h.q_bound h.count h.room_middle hC h.marks
    (MatchingCaseThree.exact_budget_exterior h.count h.room_middle hC hR h.exact_receiver_budget)

/-- An infinite strictly admissible H3 family that needs the two-neighbor
construction rather than the preserved uniform single-neighbor gate. -/
theorem two_neighbor_family {n : ℕ} (hn : 4≤n) :
    GridSpan 4 (3*n+2) (6*n+5) (expected 4 (3*n+2) (6*n+5)) := by
  have h := MatchingCaseThree.long_two_receiver_family hn
  exact grid_of_exact_donor_budget h.2.2.2.2.2

#print axioms grid_of_exact_donor_budget
#print axioms two_neighbor_family
end RectangularH3.Boundary.Matching
