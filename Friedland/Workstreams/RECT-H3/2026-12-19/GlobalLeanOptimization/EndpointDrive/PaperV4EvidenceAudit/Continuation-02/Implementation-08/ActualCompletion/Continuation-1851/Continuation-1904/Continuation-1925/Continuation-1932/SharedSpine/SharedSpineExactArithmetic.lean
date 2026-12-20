import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.SharedSpine

/-- The exact cross-product comparison behind §2 (4) to (6), after clearing
the mixed denominator. The product bound is weaker than the paper's range. -/
theorem charge_ratio_cross_mono (alpha u v : ℚ) (hu : 0 ≤ u) (huv : u ≤ v)
    (halpha : 0 ≤ alpha) (ha : alpha ≤ 1) (hv : v ≤ 1) :
    u * ((1 + v) * (1 + alpha * v)) ≤ v * ((1 + u) * (1 + alpha * u)) := by
  have hu1 : u ≤ 1 := le_trans huv hv
  have hv0 : 0 ≤ v := le_trans hu huv
  have huv1 : u * v ≤ 1 := calc
    u * v ≤ 1 * v := mul_le_mul_of_nonneg_right hu1 hv0
    _ ≤ 1 := by simpa using hv
  have hp : 0 ≤ alpha * (u * v) := mul_nonneg halpha (mul_nonneg hu hv0)
  have hp1 : alpha * (u * v) ≤ 1 := calc
    alpha * (u * v) ≤ 1 * (u * v) :=
      mul_le_mul_of_nonneg_right ha (mul_nonneg hu hv0)
    _ ≤ 1 := by simpa using huv1
  have hr : 0 ≤ (v - u) * (1 - alpha * (u * v)) :=
    mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hp1)
  have he :
      v * ((1 + u) * (1 + alpha * u)) - u * ((1 + v) * (1 + alpha * v)) =
      (v - u) * (1 - alpha * (u * v)) := by ring
  linarith only [hr, he]

/-- The four strict corner contradictions in SHARED_SPINE §2.
The form is the positively denominator-cleared strict inequality of (6). -/
theorem exact_corner_contradictions :
    ¬ ((759/1000 : ℚ) * (10 * (12/68)) < (1+12/68) * (1+(759/1000)*(12/68))) ∧
    ¬ ((759/1000 : ℚ) * (12 * (10/66)) < (1+10/66) * (1+(759/1000)*(10/66))) ∧
    ¬ ((838/1000 : ℚ) * (9 * (11/60)) < (1+11/60) * (1+(838/1000)*(11/60))) ∧
    ¬ ((838/1000 : ℚ) * (10 * (10/60)) < (1+10/60) * (1+(838/1000)*(10/60))) := by
  norm_num

end RectangularH3.SharedSpine

#print axioms RectangularH3.SharedSpine.charge_ratio_cross_mono
#print axioms RectangularH3.SharedSpine.exact_corner_contradictions
