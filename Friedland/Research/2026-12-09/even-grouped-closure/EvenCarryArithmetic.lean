import Mathlib

namespace ResearchVerification

/-- Algebraic identity for the slack/carry balance; uncompiled candidate. -/
theorem evenCarryBalance (v L k N oldN c oldc S oldS i : ℤ)
    (hk : k = N - oldN)
    (hs : S = 2 * i * v - N * L + c)
    (hp : oldS = 2 * (i - 1) * v - oldN * L + oldc) :
    2 * v - k * L + oldS = S + oldc - c := by
  rw [hk, hs, hp]
  ring

/-- Exact division prior to ceiling; uncompiled candidate. -/
theorem evenRankDivision (s d m : ℚ)
    (h : m + d ≠ 0) :
    s * m ^ 2 / (m + d) = s * (m - d) + s * d ^ 2 / (m + d) := by
  field_simp
  ring

end ResearchVerification
