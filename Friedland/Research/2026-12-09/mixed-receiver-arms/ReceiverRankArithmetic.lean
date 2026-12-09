import Mathlib

namespace ResearchVerification.Friedland

/-- The increment of a truncated rank is the truncated new capacity. -/
theorem receiver_rank_increment (N b c : ℕ) :
    min N (b + c) - min N b = min (N - b) c := by
  by_cases hb : b ≤ N
  · rw [min_eq_right hb]
    by_cases hc : b + c ≤ N
    · rw [min_eq_right hc, min_eq_right (by omega : c ≤ N - b)]
      omega
    · rw [min_eq_left (by omega : N ≤ b + c),
          min_eq_left (by omega : N - b ≤ c)]
  · rw [min_eq_left (by omega : N ≤ b + c),
        min_eq_left (by omega : N ≤ b)]
    have h : N - b = 0 := by omega
    simp [h]

/-- The two intersections with complementary receiver arms fit in the kernel budget. -/
theorem receiver_intersection_budget (a b d : ℕ) (hd : d ≤ a + b) :
    (d - a) + (d - b) ≤ d := by
  omega

#print axioms receiver_rank_increment
#print axioms receiver_intersection_budget

end ResearchVerification.Friedland
