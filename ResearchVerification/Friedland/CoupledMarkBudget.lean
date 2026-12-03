import Mathlib

namespace ResearchVerification

/-- The dimension inequality from a group quotient. -/
theorem coupledMarkDeficit (m k u : ℤ)
    (h : m * u ≤ k * (u + 1)) : (m - k) * u ≤ k := by
  nlinarith

/-- A strictly positive ordinary deficit rules out marks above twice the relation dimension. -/
theorem coupledMarkLarge (m k u : ℤ)
    (hk : 0 ≤ k) (hu : 1 ≤ u)
    (h : m * u ≤ k * (u + 1)) : m ≤ 2 * k := by
  by_contra! hn
  have hp : 0 < (m - 2 * k) * u := mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ k * (u - 1) := mul_nonneg hk (by linarith)
  nlinarith

/-- A predecessor group larger than the relation dimension has zero deficit. -/
theorem coupledMarkPredecessor (m k v : ℤ)
    (hm : k < m) (hv : 0 ≤ v) (h : m * v ≤ k * v) : v = 0 := by
  by_contra hn
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hn)
  have hp : 0 < (m - k) * v := mul_pos (by linarith) hvp
  nlinarith

end ResearchVerification
