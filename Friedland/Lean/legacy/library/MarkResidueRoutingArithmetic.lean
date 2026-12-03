import Mathlib

/-! Research diagnostic only: arithmetic parts of the routing argument.
Not yet checked by the Lean kernel. Does not prove the tangent theorem. -/
namespace OMA.MarkResidueRoutingArithmetic

theorem cross_interior (k i : ℤ) :
    (k - 1 - i) + ((k - 2) - (k - i)) = k - 3 := by ring

theorem cross_endpoints (k : ℤ) :
    (k - 2) + ((k - 2) - 0) + 0 = 2*k - 4 ∧
    (k - 2) + ((k - 2) - (k - 2)) + ((k - 2) - 0) = 2*k - 4 := by
  constructor <;> ring

theorem remaining_row_budget (k : ℤ) :
    3*(k-2) - (2*k-4) = k-2 ∧
    2*(k-2) - (k-3) = k-1 := by
  constructor <;> ring

theorem count_scaled (k m d e : ℤ) :
    k*m + k*d*e + m*(m-1)*(k-2) + m*(k-1)*(d+e) =
      k*(m+d)*(m+e)-m*(2*m+d+e-2) := by ring

theorem seven_family_perfect (t : ℤ) :
    7*(3*t+1)*(6*t-3) = (14*t-7)*(7+(3*t+1)+(6*t-3)-2) := by ring

theorem seven_family_local_budget (t : ℤ) :
    3*(7*(3*t+1)-(14*t-7)) = 7*(7+(3*t+1)-2) := by ring

#print axioms cross_interior
#print axioms cross_endpoints
#print axioms remaining_row_budget
#print axioms count_scaled
#print axioms seven_family_perfect
#print axioms seven_family_local_budget
end OMA.MarkResidueRoutingArithmetic
