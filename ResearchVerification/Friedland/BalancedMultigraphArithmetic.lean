import Mathlib

namespace ResearchVerification.Friedland.BalancedMultigraphArithmetic

/-- One transfer from a degree exceeding the other by at least two strictly
reduces the squared-degree potential, for margins and for color classes. -/
theorem degree_energy_decreases (p q : ℤ) (hp : q + 2 ≤ p) :
    (p - 1)^2 + (q + 1)^2 < p^2 + q^2 := by
  nlinarith

/-- When column-side offset maps are used, the larger plane has enough slots. -/
theorem column_capacity (h t D e : ℕ) (ht : h-t ≤ t) :
    min (D*t) (e*min t (h-t)) = min (D*t) (e*(h-t)) := by
  rw [min_eq_right ht]

/-- Swapping the two axes recovers the same budget in the other orientation. -/
theorem swapped_capacity (h t D e : ℕ) (ht : t ≤ h-t) :
    min (e*(h-t)) (D*min (h-t) t) = min (D*t) (e*(h-t)) := by
  rw [min_eq_right ht]
  exact min_comm _ _

/-- A balanced even extension can spend all anchor evaluations when the
anchor count is at most half of each local width. -/
theorem even_budget (D e s u : ℕ) (hD : 2*s ≤ D) (he : 2*s ≤ e) :
    (2*u)*s ≤ D*u ∧ (2*u)*s ≤ e*u := by
  constructor
  · calc
      (2*u)*s = (2*s)*u := by ring
      _ ≤ D*u := Nat.mul_le_mul_right u hD
  · calc
      (2*u)*s = (2*s)*u := by ring
      _ ≤ e*u := Nat.mul_le_mul_right u he

/-- Marked two-dimensional core accounting under an h-line extension. -/
theorem marked_budget (D e p0 q0 h t : ℤ) :
    (h+2)*D*e - D*(p0+t*e) - e*(q0+(h-t)*D) =
      D*(e-p0)+e*(D-q0) := by ring

/-- Perfect-budget identity for the illustrative family. -/
theorem family_budget (b t : ℤ) :
    ((t+1)*b)*((2*t+2)+b+(b+2*t)-2) = (2*t+2)*b*(b+2*t) := by ring

#print axioms degree_energy_decreases
#print axioms column_capacity
#print axioms swapped_capacity
#print axioms even_budget
#print axioms marked_budget
#print axioms family_budget

end ResearchVerification.Friedland.BalancedMultigraphArithmetic
