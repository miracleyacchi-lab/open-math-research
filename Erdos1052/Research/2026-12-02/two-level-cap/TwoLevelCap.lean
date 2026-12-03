import Mathlib

namespace Erdos1052TwoLevelCap

-- Arithmetic candidates only. Not an integrated H2 proof.
theorem composite_cap {d q L : ℕ} (hd : d ≤ L) (hq : q ≤ d) :
    d * q ≤ L ^ 2 := by
  simpa [pow_two] using Nat.mul_le_mul hd (hq.trans hd)

theorem lifted_cap {a L : ℕ} (ha : 1 ≤ a) (h : a - 1 ≤ L ^ 2) :
    a ≤ L ^ 2 + 1 := by
  omega

#print axioms composite_cap
#print axioms lifted_cap

end Erdos1052TwoLevelCap
