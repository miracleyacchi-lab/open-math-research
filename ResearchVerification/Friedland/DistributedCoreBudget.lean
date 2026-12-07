import Mathlib

namespace ResearchVerification.Friedland

/-- Remaining scalar core dimensions after all pure blocks. -/
theorem distributed_core_budget (s d k m n h : ℤ)
    (hs : s = d + 1) (hn : n = s * d * d)
    (hh : h = k * (m + d) - n) :
    2 * s * (d * d - k) - 2 * k * (m - d) =
      2 * k * (d - 1) - 2 * h := by
  rw [hh, hn, hs]
  ring

/-- Nonnegative ceiling slack makes the core budget sufficient arithmetically. -/
theorem distributed_core_budget_le (s d k m n : ℤ)
    (hs : s = d + 1) (hn : n = s * d * d)
    (h : n ≤ k * (m + d)) :
    2 * s * (d * d - k) - 2 * k * (m - d) ≤ 2 * k * (d - 1) := by
  have he := distributed_core_budget s d k m n (k * (m + d) - n) hs hn rfl
  linarith

end ResearchVerification.Friedland
