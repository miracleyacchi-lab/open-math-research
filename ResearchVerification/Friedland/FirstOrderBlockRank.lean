import Mathlib

namespace ResearchVerification.Friedland

/-- Two distinct scalar slopes give independent evaluations. -/
theorem firstOrderDistinctSlope {F : Type*} [Field F] (s t x y : F)
    (hst : s ≠ t) (h₁ : x + y = 0) (h₂ : s * x + t * y = 0) :
    x = 0 ∧ y = 0 := by
  have hz : (s - t) * x = 0 := by linear_combination h₂ - t * h₁
  have hx : x = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst)
  exact ⟨hx, by simpa [hx] using h₁⟩

/-- Two-form relation budget after background evaluations. -/
theorem firstOrderTwoFormBudget (a b r t m : ℤ) :
    2*(a-t-m)*(b-t-m)+(t+m)*((a-t-m)+(b-t-m))+t*(t-1)-2*(r-t-m) =
      ((a-t)*(b-t)-(r-t))+((a-m)*(b-m)-(r-m))-m*(m-1) := by ring

/-- The dominant color is exactly the receiver-only kernel budget. -/
theorem firstOrderColorBudget (a b r t m : ℤ) :
    (a-t-m)*(b-t-m)+t*((a-t-m)+(b-t-m))+t*(t-1)-(r-t-m) =
      (a-m)*(b-m)-(r-m) := by ring

/-- Simplification of the exact relation dimension to the maximal block rank. -/
theorem firstOrderBlockRankArithmetic (x y n : ℤ) (hn : 0 ≤ n) :
    max 0 x + max 0 y - max (max 0 y) (x+y-n) =
      min (max 0 x) (n+max 0 (-y)) := by omega

/-- Critical-dimension numerator identity used for the balanced-group bound. -/
theorem firstOrderCriticalNumerator (a b c : ℤ) :
    (a*c-1)*(a+b+c-2)-2*a*b*c = a*c*(a+c-b-2)-(a+b+c-2) := by ring

/-- For an odd first axis the large balanced group has no kernel. -/
theorem firstOrderOddGroupBudget (d b r : ℤ) :
    (2*d+1-(d+1))*(b-(d+1))-(r-(d+1)) = d*b-r-(d+1)*(d-1) := by ring

#print axioms firstOrderDistinctSlope
#print axioms firstOrderTwoFormBudget
#print axioms firstOrderColorBudget
#print axioms firstOrderBlockRankArithmetic
#print axioms firstOrderCriticalNumerator
#print axioms firstOrderOddGroupBudget

end ResearchVerification.Friedland
