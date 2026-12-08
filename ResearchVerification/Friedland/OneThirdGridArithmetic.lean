import Mathlib

namespace ResearchVerification

/-- The exact point count for one distinguished block in each long axis. -/
theorem oneThirdGrid_count (u v p q : ℕ) :
    ((3*u+p)*(3*v+q)+2)/3 = 3*u*v+u*q+v*p+(p*q+2)/3 := by
  have h : (3*u+p)*(3*v+q)+2 = 3*(3*u*v+u*q+v*p)+(p*q+2) := by ring
  rw [h]
  omega

/-- On the one-third hyperplane the dimension-count denominator is 3a. -/
theorem oneThirdGrid_denominator (a b c : ℕ) (h : b+c=2*a+2) :
    a+b+c-2=3*a := by omega

end ResearchVerification
