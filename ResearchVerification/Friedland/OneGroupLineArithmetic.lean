import Mathlib

namespace ResearchVerification.Friedland

/-- The one-group square d=1 budget implies twice the remainder is at least m. -/
theorem oneGroupLineSquareHalf (m t : ℕ) (h : m * m ≤ t * (2 * m + 1)) :
    m ≤ 2 * t := by
  by_contra hn
  have hh : 2 * t + 1 ≤ m := by omega
  have hm : (2 * t + 1) * m ≤ m * m := Nat.mul_le_mul_right m hh
  nlinarith

/-- The residue calculation for the neighboring polynomial eigenvectors. -/
theorem oneGroupLinePoleNumerator {F : Type*} [CommRing F] (x y z a b : F) :
    a * (x-y)*(x-z) + b*(z-x)*(x-y) = (a-b)*(x-y)*(x-z) := by ring

end ResearchVerification.Friedland
