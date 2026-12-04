import Mathlib

namespace ResearchVerification.Friedland

/-- Change of the normal dimension on adding one own mark. -/
theorem projectedRow_step (a b r t : ℤ) :
    (a-t)*(b-t)-(r-t) - ((a-t-1)*(b-t-1)-(r-t-1)) = a+b-2-2*t := by
  ring

/-- Dimension update for the mixed-axis growth construction. -/
theorem projectedRow_growth (a b r t n m L : ℤ) :
    (a+m-t)*(b+n-t) - (r+n*(a-t)+m*(b-t)+m*n-L-t) =
      (a-t)*(b-t)-(r-t)+L := by
  ring

/-- An exact-rank obstruction to adding unequal normal dimensions. -/
theorem projectedRow_strictGap (h s d v : ℤ)
    (_h₁ : 2*s ≤ h) (h₂ : h-2*s < d) (h₃ : v < 2*s) :
    h-2*s+v < min (d+v) h := by
  exact lt_min (by omega) (by omega)

/-- A saturated correction plus a projected larger-source image. -/
theorem projectedRow_quotientBudget (h s v : ℤ) :
    (h-2*s+min v (2*s))-(h-2*s)=min v (2*s) := by
  ring

/-- A critical-format example where naive mixed source rank is too large. -/
theorem projectedRow_example :
    (9-2)*(10-2)-(44-2 : ℤ)=14 ∧
    (9-3)*(10-3)-(44-3 : ℤ)=1 ∧
    (17-2*2 : ℤ)+min (2*1) (2*2)=15 ∧
    min (14+2*1 : ℤ) 17=16 := by
  norm_num

#print axioms projectedRow_step
#print axioms projectedRow_growth
#print axioms projectedRow_strictGap
#print axioms projectedRow_quotientBudget
#print axioms projectedRow_example
end ResearchVerification.Friedland
