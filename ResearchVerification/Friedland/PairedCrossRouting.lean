import Mathlib

namespace ResearchVerification.Friedland

/-- Rewriting the relation-dimension formula as a four-way rank minimum. -/
theorem pairedCrossRankFormula (d f g z : ℤ) :
    2*d - max 0 (max (2*d-(f+g+z)) (max (d-f-z) (d-g-z))) =
      min (2*d) (min (f+g+z) (min (d+f+z) (d+g+z))) := by omega

/-- The exact rank formula is full if the three pair budgets suffice. -/
theorem pairedCrossFullBudget (d f g z : ℤ)
    (h₁ : 2*d ≤ f+g+z) (h₂ : d ≤ f+z) (h₃ : d ≤ g+z) :
    min (2*d) (min (f+g+z) (min (d+f+z) (d+g+z))) = 2*d := by omega

/-- A shared boundary token can serve both demands in the arithmetic pair budget. -/
theorem pairedCrossBoundaryBudget (d f z E : ℤ)
    (hf : f ≤ d) (hz : d ≤ f+z) (hE : 2*d ≤ E) :
    d ≤ f+z ∧ d ≤ (E-f-z)+z := by omega

/-- Prefix increments in a receiver's descending token stream. -/
theorem pairedCrossPrefixStep (m j : ℤ) :
    (j+1)*(2*m-(j+1)-1)-j*(2*m-j-1) = 2*(m-j-1) := by ring

/-- An odd multiple of an odd half-capacity has the required residue. -/
theorem pairedCrossHalfResidue (u v : ℤ) :
    let T := 2*u+1
    let a := (2*v+1)*T
    a*(a-2)-T = (2*T)*(u*(2*v+1)^2+2*v^2-1) := by
  dsimp
  ring

/-- Algebraic part of the perfect-family parameter calculation. -/
theorem pairedCrossPerfectAB (m s n : ℤ) :
    let C := m*(m-1)
    let a := (m*(s+1)+1)*n-m
    let k := (s+1)*n-2
    let d := a*(a-2)-(k+1)*C
    let h := (s+1)*d
    a*(h-a+2) = (k+1)*(m*h+d-C) := by
  dsimp
  ring

#print axioms pairedCrossRankFormula
#print axioms pairedCrossFullBudget
#print axioms pairedCrossBoundaryBudget
#print axioms pairedCrossPrefixStep
#print axioms pairedCrossHalfResidue
#print axioms pairedCrossPerfectAB
end ResearchVerification.Friedland
