import Mathlib

namespace ResearchVerification

/-- A uniform deficit in all cyclic blocks survives the total rounding slack. -/
theorem cyclicOrbitDeficitArithmetic (r s k N R slack : ℕ)
    (hsize : N + slack = r * s) (hrank : R ≤ N)
    (hcap : R + r * k ≤ r * s) :
    r * k ≤ slack + (N - R) := by
  omega

/-- No uniform positive block loss can occur in a full perfect configuration. -/
theorem cyclicOrbitPerfectObstruction (r s k N R : ℕ)
    (hr : 0 < r) (hk : 0 < k) (hsize : N = r * s)
    (hcap : R + r * k ≤ r * s) : R < N := by
  have hp : 0 < r * k := Nat.mul_pos hr hk
  omega

end ResearchVerification
