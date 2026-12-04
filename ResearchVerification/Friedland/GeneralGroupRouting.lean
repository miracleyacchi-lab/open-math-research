import Mathlib

namespace ResearchVerification.Friedland

/-- The third term in the two-form residual maximum is redundant at the threshold. -/
theorem twoFormResidualThreshold (d budget cutoff : ℤ)
    (hc : budget ≤ 2 * cutoff) :
    max 0 (max (2*d-budget) (d-cutoff)) = max 0 (2*d-budget) := by
  have ht : d-cutoff ≤ max 0 (2*d-budget) := by
    by_cases hd : d ≤ cutoff
    · exact le_trans (by omega : d-cutoff ≤ 0) (le_max_left _ _)
    · exact le_trans (by omega : d-cutoff ≤ 2*d-budget) (le_max_right _ _)
  rw [← max_assoc, max_eq_left ht]

/-- Exact budget arithmetic for the two-form rank. -/
theorem twoFormRankThreshold (d budget cutoff : ℤ)
    (hc : budget ≤ 2 * cutoff) :
    2*d - max 0 (max (2*d-budget) (d-cutoff)) = min (2*d) budget := by
  rw [twoFormResidualThreshold d budget cutoff hc]
  by_cases hd : 2*d ≤ budget
  · simp [max_eq_left (by omega : 2*d-budget ≤ 0), min_eq_left hd]
  · rw [max_eq_right (by omega : 0 ≤ 2*d-budget), min_eq_right (by omega : budget ≤ 2*d)]
    ring

/-- Budget for balanced groups of any size, with no dimension truncation. -/
theorem generalGroupBudget (a b c r m : ℤ) :
    c*((a-m)*(b-m)-(r-m)) =
      (r-m*c)*(a+b-2)+c*m*(m-1)-(r*(a+b+c-2)-a*b*c) := by ring

/-- Removing j pure rows removes exactly this much cross capacity. -/
theorem generalGroupTokenPrefix (m j : ℤ) :
    m*(m-1)-(m-j)*(m-j-1) = j*(2*m-j-1) := by ring

/-- A token-prefix complement corresponds to an odd square. -/
theorem generalGroupSquarePrefix (m j : ℤ) :
    4*(m*(m-1)-j*(2*m-j-1))+1 = (2*(m-j)-1)^2 := by ring

/-- Perfect-family algebra before specializing any of the group sizes. -/
theorem generalGroupPerfectProduct (m s n : ℤ) :
    let a := (m*(s+1)+1)*n-m
    let k := (s+1)*n-2
    let d := a*(a-2)-(k+1)*m*(m-1)
    let h := (s+1)*d
    let b := h-a+2
    a*b = (k+1)*(m*h+d-m*(m-1)) := by
  dsimp
  ring

#print axioms twoFormResidualThreshold
#print axioms twoFormRankThreshold
#print axioms generalGroupBudget
#print axioms generalGroupTokenPrefix
#print axioms generalGroupSquarePrefix
#print axioms generalGroupPerfectProduct
end ResearchVerification.Friedland
