import Mathlib

namespace ResearchVerification.Friedland

/-- The remaining row budget after the first surplus phase. -/
theorem surplusPairBudget (c q d h : ℤ) :
    (c - 2*q)*d - 2*c = q*(h-2*d) - (2*c+q*h-c*d) := by ring

/-- Difference between the full primary capacities for size 3 and size 2. -/
theorem surplusPairFirstCapacity (h d : ℤ) :
    (h-d+2) - 2 = h-d := by ring

/-- Arithmetic of the perfect family; no geometric statement is encoded. -/
theorem surplusPairFamilyAB (n : ℤ) :
    (5*n+3)*(2*(25*n^2+16*n+1)-(5*n+3)+2) =
      (2*n+1)*(5*(25*n^2+16*n+1)-2) := by ring

theorem surplusPairFamilyPerfect (n : ℤ) :
    (2*n*(5*(25*n^2+16*n+1)-2)) *
      (2*(25*n^2+16*n+1)+4*n*(25*n^2+16*n+1)) =
      (5*n+3)*(2*(25*n^2+16*n+1)-(5*n+3)+2)*
        (4*n*(25*n^2+16*n+1)) := by ring

theorem surplusPairFamilyResidual (n d : ℤ) :
    4*n*d-2*(2*n*(d-2)) = 8*n := by ring

theorem surplusPairFamilyPacking (n : ℤ) (hn : 1 ≤ n) :
    5*n+5 ≤ 25*n^2+16*n+1 := by
  have hn0 : 0 ≤ n := by omega
  have hs : 0 ≤ n*n := mul_nonneg hn0 hn0
  nlinarith

#print axioms surplusPairBudget
#print axioms surplusPairFirstCapacity
#print axioms surplusPairFamilyAB
#print axioms surplusPairFamilyPerfect
#print axioms surplusPairFamilyResidual
#print axioms surplusPairFamilyPacking
end ResearchVerification.Friedland
