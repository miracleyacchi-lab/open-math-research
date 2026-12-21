import ThirdG8IsolatedTail2342
import Mathlib.Data.Rat.Defs

namespace RectangularH3.ThirdG9

/-- An intermediate edge-count pattern satisfies the same affine
lower bound as the two endpoint patterns. No guessed independence of
the actual local tests is used in this interpolation. -/
theorem g8_affine_between_endpoints2342 (T W C E F θ : ℚ)
    (hT : 0 < T) (hW₀ : 0 ≤ W) (hW₁ : W ≤ T)
    (hChord : (F-E)*W ≤ T*(C-E)) :
    min E (F-θ*T) ≤ C-θ*W := by
  by_cases h : E ≤ F-θ*T
  · rw [min_eq_left h]
    have hn := mul_nonneg (show 0 ≤ F-θ*T-E by linarith) hW₀
    have hp : 0 ≤ T*(C-θ*W-E) := by nlinarith
    by_contra! hz
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hT (by linarith))
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have hn := mul_nonneg (show 0 ≤ θ*T-F+E by linarith) (show 0 ≤ T-W by linarith)
    have hp : 0 ≤ T*(C-θ*W-(F-θ*T)) := by nlinarith
    by_contra! hz
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hT (by linarith))

end RectangularH3.ThirdG9
