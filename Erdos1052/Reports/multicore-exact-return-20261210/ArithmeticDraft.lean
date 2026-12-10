import Mathlib

/- Arithmetic-only draft, not compiled or submitted. -/
namespace ResearchVerification.MulticoreExactReturnDraft

theorem gapTwoOffset (x P R : ℤ) (t : ℕ) (hx : x + 1 ≠ 0)
    (hP : (x + 1) * P = x ^ t + 1)
    (hR : (x + 1) * R = x ^ (t + 2) + 1) :
    x ^ 2 * P - R = x - 1 := by
  have he : (x + 1) * (x ^ 2 * P - R) = (x + 1) * (x - 1) := by
    calc
      _ = x ^ 2 * ((x + 1) * P) - (x + 1) * R := by ring
      _ = x ^ 2 * (x ^ t + 1) - (x ^ (t + 2) + 1) := by rw [hP, hR]
      _ = _ := by rw [pow_add]; ring
  exact mul_left_cancel₀ hx he

theorem interceptStep (M B C p z : ℤ) (hp : p = M * B * z - 1) :
    M * B * C - p = M * B * (C - z) + 1 := by
  rw [hp]
  ring

end ResearchVerification.MulticoreExactReturnDraft
