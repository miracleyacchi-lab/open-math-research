import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.ThirdG9

/-- The singleton normalized-bridge budget in G9 Step C. Here x=2t−rank:
the leftover rank margin pays at least one unit beyond the original
G8 proportional loss (the only extra unit occurs at rank two in G2). -/
theorem singleton_normalized_bridge_margin {t x w : ℚ}
    (ht : 0<t) (hx : 2≤x) (hxt : x≤2*t) (hw : 0≤w) :
    1 ≤ x^2+x*w-(3+w/t)*x^2/4 := by
  have htx : 0 ≤ 1-x/(4*t) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0<4*t)).mpr
    nlinarith
  have hnon : 0 ≤ x*w*(1-x/(4*t)) :=
    mul_nonneg (mul_nonneg (by linarith) hw) htx
  have hs : 1≤x^2/4 := by nlinarith [sq_nonneg (x-2)]
  calc
    1 ≤ x^2/4 + x*w*(1-x/(4*t)) := by linarith
    _ = x^2+x*w-(3+w/t)*x^2/4 := by ring

/-- This is the margin in the original distinct-group large-q special
source case. It is separate from any simple-spectrum or grid assertion. -/
theorem special_source_large_q_margin {t x w : ℚ}
    (ht : 6≤t) (hw : 0≤w) :
    1≤(t-1)^2-(t+2)*x+x^2+(t-1)*w := by
  have hprod : 0≤(t-1)*w := mul_nonneg (by linarith) hw
  have h := sq_nonneg (2*x-(t+2))
  nlinarith [sq_nonneg (t-6)]

#print axioms singleton_normalized_bridge_margin
#print axioms special_source_large_q_margin
end RectangularH3.ThirdG9
