import Mathlib

namespace ResearchVerification.Friedland

/-- Increasing every marked group by one preserves the normal budget. -/
theorem uniformCommonRowGroupGrowth (a b r t q j : ℤ) :
    (a+q-(t+1))*(b+q-(t+1))-
      (r+(q-1)*(a+b-2*t)+(q-1)^2+1-2*j-(t+1)) =
      (a-t)*(b-t)-(r-t)+2*j := by ring

/-- Mixed-axis growth, with a common parameter for the new arms. -/
theorem uniformCommonRowMixedAxis (a b r t n m j : ℤ) :
    (a+m-t)*(b+n-t)-(r+n*(a-t)+m*(b-t)+m*n-j-t) =
      (a-t)*(b-t)-(r-t)+j := by ring

/-- The row and column constraints are counted without duplication. -/
theorem uniformCommonRowBlockBudget (a b t q j : ℤ) :
    ((a-t)*(q-1)-j)+((b-t)*(q-1)-j)+(q-1)*(q-2)+q =
      (q-1)*(a+b-2*t)+(q-1)^2+1-2*j := by ring

/-- A nonconstant cycle color separates the two missing coefficients. -/
theorem uniformCommonRowTwoColors {F : Type*} [Field F]
    (x y l m : F) (hne : l ≠ m) (h1 : x+l*y = 0) (h2 : x+m*y = 0) :
    x = 0 ∧ y = 0 := by
  have hm : (l-m)*y = 0 := by
    calc
      (l-m)*y = (x+l*y)-(x+m*y) := by ring
      _ = 0 := by simp [h1,h2]
  have hy : y = 0 := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hy] using h1, hy⟩

/-- The perfect-family dimension identity. -/
theorem uniformCommonRowPerfect (s k d : ℤ) :
    (k*((2*s+3)*d-2))*((s+1)*d+k*((s+1)*d)) =
      ((k+1)*((2*s+3)*d-2))*(k*((s+1)*d)) := by ring

/-- Remaining cross-only budget at a perfect sharing threshold. -/
theorem uniformCommonRowPerfectResidual (s k d : ℤ) :
    (k*((s+1)*d)-(s+1)*k*(d-2))*d = 2*k*((s+1)*d) := by ring

#print axioms uniformCommonRowGroupGrowth
#print axioms uniformCommonRowMixedAxis
#print axioms uniformCommonRowBlockBudget
#print axioms uniformCommonRowTwoColors
#print axioms uniformCommonRowPerfect
#print axioms uniformCommonRowPerfectResidual
end ResearchVerification.Friedland
