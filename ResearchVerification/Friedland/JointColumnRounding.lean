import Mathlib

namespace ResearchVerification

/-- The independent marked-column and free-column conormal budgets. -/
theorem jointColumnSignedBudget (d b h u : ℤ) :
    d*b*((d-1)*(b-1)+1-h+u) -
      ((d-1)*(b-1)+1-h)*(d+b+((d-1)*(b-1)+1-h+u)-2) =
    ((d-1)*(b-1)+1-h)*h+(d+b-2+h)*u := by
  ring

/-- Full batches and the shared remainder have no hidden capacity loss. -/
theorem jointColumnRemainderBudget (d f p u k q : ℤ) :
    (d*f+p)+u*(d*k+q) = d*(f+u*k)+(p+u*q) := by
  ring

/-- Exact perfect rank identity for the two-parameter rectangular family. -/
theorem jointColumnPerfectFamily (v l : ℤ) :
    3*((4+(3*v+2)*l)*(3*v)*((l+1)*(6*v-2))) =
    ((4+(3*v+2)*l)*(6*v-2))*
      ((4+(3*v+2)*l)+3*v+(l+1)*(6*v-2)-2) := by
  ring

#print axioms jointColumnSignedBudget
#print axioms jointColumnRemainderBudget
#print axioms jointColumnPerfectFamily

end ResearchVerification
