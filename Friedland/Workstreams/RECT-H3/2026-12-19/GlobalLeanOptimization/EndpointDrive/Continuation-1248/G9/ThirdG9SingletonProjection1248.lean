import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.ThirdG9

/-- Exact rational Step C margin for a singleton, on the positive-loss
branch x = 2t-r >= 2. The rank-two bridge correction is at most one. -/
theorem g9_singleton_g8_g2_margin (t x w loss bridge : ℚ)
    (ht : 0 < t) (hx : 2 ≤ x) (hxt : x ≤ 2*t) (hw : 0 ≤ w)
    (hloss : loss ≤ (3 + w/t) * x^2/4) (hbridge : bridge ≤ 1) :
    loss + bridge ≤ x^2 + x*w := by
  have h0x : 0 ≤ x := by linarith
  have hp : 0 ≤ x*w := mul_nonneg h0x hw
  have hx2 : 4 ≤ x^2 := by nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ x+2 by linarith)]
  have hprod : x*w*x ≤ x*w*(2*t) := mul_le_mul_of_nonneg_left hxt hp
  have hdiv : x*x*w / t ≤ 2*x*w := by
    apply (div_le_iff₀ ht).2
    nlinarith
  have hrew : (3+w/t)*x^2/4 = (3*x^2+x*x*w/t)/4 := by ring
  rw [hrew] at hloss
  linarith

#print axioms g9_singleton_g8_g2_margin
end RectangularH3.ThirdG9
