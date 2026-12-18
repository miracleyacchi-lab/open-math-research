import Mathlib
import ElevenCone

namespace RectangularH3.ElevenCore

/-- All ordered pairs of blocks in an adjacent-type assembly are among
the equal-type or adjacent-type tests. -/
theorem adjacent_pair_coverage {I : Type*} (t : I → ℕ) (q : ℕ)
    (ht : ∀ i, t i = q ∨ t i = q+1) (i j : I) :
    t i ≤ t j+1 ∧ t j ≤ t i+1 := by
  rcases ht i with hi | hi <;> rcases ht j with hj | hj <;> omega

/-- Once the actual equations split into ordered blocks, triviality of
every local kernel forces triviality of the entire covector family.
No bound on the number of blocks is required. -/
theorem ordered_block_assembly
    {I : Type*} {V : I → I → Type*}
    [∀ i j, Zero (V i j)]
    (P : ∀ i j, V i j → Prop)
    (local_zero : ∀ i j (v : V i j), P i j v → v = 0)
    (z : ∀ i j, V i j)
    (hz : ∀ i j, P i j (z i j)) : z = 0 := by
  funext i j
  exact local_zero i j (z i j) (hz i j)

/-- Polynomial nonvanishing conditions can be imposed simultaneously
in an integral domain. This is the algebraic part of the common-open
argument; evaluation at a common point is a separate obligation. -/
theorem simultaneous_polynomial_nonzero
    {R : Type*} [CommRing R] [IsDomain R]
    (p : List R) (hp : ∀ x ∈ p, x ≠ 0) : p.prod ≠ 0 := by
  induction p with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hp a (by simp)) (ih (by
      intro x hx
      exact hp x (by simp [hx])))

#print axioms adjacent_pair_coverage
#print axioms ordered_block_assembly
#print axioms simultaneous_polynomial_nonzero

end RectangularH3.ElevenCore
