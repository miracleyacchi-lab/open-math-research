import Mathlib

namespace ResearchVerification.Friedland.MultiTargetPoleArithmetic

/-- Dimension accounting for the saturated row-separated marked core. -/
theorem cell_budget (D e s t : ℤ) :
    D*((t+1)*e-s)+e*((D-t+1)*D)+D*s = (D+2)*D*e := by ring

/-- Exact perfect global budget for the even-width family. -/
theorem perfect_family (d : ℤ) :
    (2*d*(2*d+1)*(d+1))*((2*d+2)+2*d*(2*d+1)+4*d*(d+1)-2) =
      (2*d+2)*(2*d*(2*d+1))*(4*d*(d+1)) := by ring

/-- Critical gap, in sorted order. -/
theorem critical_gap (d : ℤ) :
    (2*d+1)*(2*d*(2*d+1)-1)-4*d*(d+1) = 8*d^3+4*d^2-4*d-1 := by ring

/-- The new family has sufficient column capacity. -/
theorem column_capacity (d : ℕ) : (2*d)*(2*d) = (4*d)*d := by ring

#print axioms cell_budget
#print axioms perfect_family
#print axioms critical_gap
#print axioms column_capacity

end ResearchVerification.Friedland.MultiTargetPoleArithmetic
