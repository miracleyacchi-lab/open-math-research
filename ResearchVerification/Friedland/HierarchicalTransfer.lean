import Mathlib

namespace ResearchVerification.Friedland

/-- A pair of primary evaluations cancels exactly. -/
theorem hierarchicalCancel {F : Type*} [Field F]
    (x y z e f : F) (he : e ≠ 0) :
    ((x + e * y) - (x + e * f * z)) / e = y - f * z := by
  field_simp [he] <;> ring

/-- Primary and outgoing rows exhaust the group budget. -/
theorem hierarchicalBudget (n h : ℤ) :
    n * (h - n - 1) + n * (n + 1) = n * h := by ring

/-- Coordinate quotient count before applying max(0, ·). -/
theorem hierarchicalQuotientCount (a b r n : ℤ) :
    (a - n - 1) * (b - n - 1) - (r - n - 1) =
      (a*b-r-(a+b-2)) - n*(a+b-2-n-1) := by ring

/-- The perfect-format parity obstruction at a single saturated target. -/
theorem hierarchicalOddTarget (p incoming d : ℤ)
    (hp : ∃ t : ℤ, p = 2*t) (hi : ∃ t : ℤ, incoming = 2*t)
    (hd : ∃ t : ℤ, d = 2*t+1) : p + incoming ≠ d := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hi
  obtain ⟨z, hz⟩ := hd
  omega

/-- Perfect family used in the obstruction. -/
theorem hierarchicalPerfectFamily (u v : ℤ) :
    (3*u*v)*((2*u+2*v-2)+3*(2*u+2*v-2)) =
      (2*u)*(2*v)*(3*(2*u+2*v-2)) := by ring

#print axioms hierarchicalCancel
#print axioms hierarchicalBudget
#print axioms hierarchicalQuotientCount
#print axioms hierarchicalOddTarget
#print axioms hierarchicalPerfectFamily
end ResearchVerification.Friedland
