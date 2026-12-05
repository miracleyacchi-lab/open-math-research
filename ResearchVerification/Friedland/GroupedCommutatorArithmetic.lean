import Mathlib

namespace ResearchVerification.Friedland

/-- The residual column budget after removing the grouped pivot arms. -/
theorem groupedCommutatorBudget (n u v q t : ℤ) :
    (n*q+t)*(n+u+v-2) - n*(u*v-(u-q)*(v-q)) =
      n*q*(n+q-2)+t*(n+u+v-2) := by
  ring

/-- Divisibility of the mark count along the grouped axis leaves sufficient budget. -/
theorem groupedCommutatorDivisible (n u v q : ℤ) (hn : 0 < n)
    (h : n*u*v ≤ (n*q)*(n+u+v-2)) :
    (u-q)*(v-q) ≤ q*(n+q-2) := by
  by_contra! hb
  have hp := mul_pos hn (sub_pos.mpr hb)
  nlinarith

/-- The floor of the mark count divided by the largest axis is at most half the smallest axis. -/
theorem groupedCommutatorHalf (n u v q r : ℤ)
    (hn : 3 ≤ n) (hu : 3 ≤ u) (huv : u ≤ v) (hvn : v ≤ n)
    (hqr : n*q ≤ r) (h : (r-1)*(n+u+v-2) < n*u*v) : 2*q ≤ u := by
  by_contra! hb
  have h1 : 0 ≤ 2*q-u-1 := by omega
  have h3 : 0 < 2*(r-1)-n*u := by
    nlinarith [mul_nonneg (show 0 ≤ n by omega) h1]
  have hs : 0 < n+u+v-2 := by omega
  have h4 := mul_pos h3 hs
  have h5 := mul_pos (show 0 < n*u by positivity) (show 0 < n+u+v-2-2*v by omega)
  nlinarith

#print axioms groupedCommutatorBudget
#print axioms groupedCommutatorDivisible
#print axioms groupedCommutatorHalf

end ResearchVerification.Friedland
