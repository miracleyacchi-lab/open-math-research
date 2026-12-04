import Mathlib

namespace ResearchVerification.Friedland.RectangularPoleArithmetic

/-- Exact local budget of the asymmetric three-dimensional core and graph extensions. -/
theorem cell_budget (D e k : ℤ) :
    let a := D-e+2
    let p := 2*e-1+e*k
    let q := D*(D-e-k)+1
    a+D*p+e*q-2 = a*D*e := by
  dsimp
  ring

/-- One-cell rectangular gluing preserves the perfect budget. -/
theorem grid_budget (a D e p q : ℤ)
    (h : a+D*p+e*q-2 = a*D*e) :
    (p*q)*(a+D*p+e*q-2) = a*(D*p)*(e*q) := by
  rw [h]
  ring

/-- Substitution solving the former all-axis bounded-block obstruction family. -/
theorem obstruction_family (d : ℤ) :
    let D := 3*d-2
    let e := d
    let k := d-2
    let a := D-e+2
    let p := 2*e-1+e*k
    let q := D*(D-e-k)+1
    a=2*d ∧ p=d^2-1 ∧ q=3*d^2-2*d+1 ∧
      e*q=D*p+4*d-2 ∧ p*q=D*p*d+p := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Shared row determinant in the three-dimensional core. -/
theorem shared_det (e : ℤ) : e^2-(e-1)^2=2*e-1 := by ring

#print axioms cell_budget
#print axioms grid_budget
#print axioms obstruction_family
#print axioms shared_det

end ResearchVerification.Friedland.RectangularPoleArithmetic
