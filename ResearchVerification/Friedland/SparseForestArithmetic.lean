import Mathlib

namespace ResearchVerification
namespace Friedland

/-- A simple forest on `t` marks supports at most `t-1` distinct shared rows.
The assumed row-local nullities then give this lower bound on the specialized corank. -/
theorem sparseForestPrivateBudget (n t shared privateRows e delta : ℕ)
    (hcount : privateRows + shared = n) (hforest : shared + 1 ≤ t)
    (hnull : privateRows * e ≤ delta) : (n + 1 - t) * e ≤ delta := by
  have hp : n + 1 - t ≤ privateRows := by omega
  exact le_trans (Nat.mul_le_mul_right e hp) hnull

/-- Arithmetic for the infinite obstruction family, not a generic corank bound. -/
theorem sparseForestFamilyArithmetic (v : ℤ) :
    (4*v-7)*(3*v+1)-6*v*(2*v-3) = v-7 ∧
    6*v-(3*v+1)-(2*v-4) = v+3 ∧
    (v+3)-(5+(v-1)-2) = 1 := by
  constructor
  · ring
  constructor
  · ring
  · ring

end Friedland
end ResearchVerification
