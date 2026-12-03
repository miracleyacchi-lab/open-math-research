import Mathlib

namespace Erdos1052QuotientDescent

/-- Arithmetic kernel only; the full forest reduction is in README.md. -/
theorem descent_identity (x u p z : ℤ) (hx : x ≠ 0)
    (hu : u = x*x*z - x + 1)
    (hp : x*(p-1) = 2*(u-1)) : p+1 = 2*x*z := by
  have h : x * (p+1 - 2*x*z) = 0 := by
    calc
      x * (p+1 - 2*x*z) = x*(p-1) - 2*(u-1) := by rw [hu]; ring
      _ = 0 := by rw [hp]; ring
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hx h0).elim
  · linarith

end Erdos1052QuotientDescent
#print axioms Erdos1052QuotientDescent.descent_identity
