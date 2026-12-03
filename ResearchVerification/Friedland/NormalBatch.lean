import Mathlib

namespace ResearchVerification

/-- Elimination of the two constraints on a selected normal column. -/
theorem normalBatchElimination {K : Type*} [Field K]
    (vi vj wi wj r s z : K)
    (hi : wi*r + vi*s + z = 0) (hj : wj*r + vj*s + z = 0) :
    (vj-vi)*s = (wi-wj)*r ∧ (vj-vi)*z = (vi*wj-vj*wi)*r := by
  constructor
  · linear_combination hj - hi
  · linear_combination vj*hi - vi*hj

/-- The divided-difference coefficient is symmetric in the two labels. -/
theorem normalBatchCoefficientSymm {K : Type*} [Field K]
    (vi vj wi wj : K) (hne : vj ≠ vi) :
    (vi*wj-vj*wi)/(vj-vi) = (vj*wi-vi*wj)/(vi-vj) := by
  have h₁ : vj-vi ≠ 0 := sub_ne_zero.mpr hne
  have h₂ : vi-vj ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  field_simp [h₁, h₂] <;> ring

/-- Orthogonality of the evaluation of a three-by-three alternating form. -/
theorem normalBatchSkewOrthogonal {K : Type*} [CommRing K]
    (u v w x y z : K) :
    x*(u*y+v*z) + y*(-u*x+w*z) + z*(-v*x-w*y) = 0 := by
  ring

/-- Exact residual budget for the independent marked columns and unmarked columns. -/
theorem normalBatchResidualBudget (a b t h p : ℤ)
    (hp : p = (a-1)*(t-1)+1-h) :
    (a*t-p)*(b-p)+p*h = a*b*t-p*(a+b+t-2) := by
  rw [hp]
  ring

/-- When the normal dimension divides the slice width, batches use the full budget. -/
theorem normalBatchDivisibleBudget (p q m h t : ℤ) (ht : t=m*h) :
    p*h-q*t=(p-q*m)*h := by
  rw [ht]
  ring

end ResearchVerification

#print axioms ResearchVerification.normalBatchElimination
#print axioms ResearchVerification.normalBatchCoefficientSymm
#print axioms ResearchVerification.normalBatchSkewOrthogonal
#print axioms ResearchVerification.normalBatchResidualBudget
#print axioms ResearchVerification.normalBatchDivisibleBudget
