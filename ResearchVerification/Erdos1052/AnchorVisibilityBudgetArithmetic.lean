import Mathlib

namespace ResearchVerification

/-- Positive-part dual inequality for one vertex. -/
theorem anchor_visibility_positive_part (x d : ℚ) :
    x ≤ d / 6 + max 0 (x - d / 6) := by
  have h : x - d / 6 ≤ max 0 (x - d / 6) := le_max_right _ _
  linarith

/-- Remaining binary excess after subtracting the two anchor leaves. -/
theorem anchor_visibility_residual :
    (2 : ℚ) - 2 / 3 - 3 / 7 = 19 / 21 := by
  norm_num

/-- Rational bound after the finite positive bonus certificate and infinite tail. -/
theorem anchor_visibility_budget :
    (19 : ℚ) / 126 + 9 / 100 + 363 / 131072 < 49 / 200 := by
  norm_num

/-- Taylor majorant is strictly smaller than the exact balance lower bound. -/
theorem anchor_visibility_final_gap :
    (3684461584 : ℚ) / 1851121125 <
      2 / ((1 + 1 / (2 : ℚ)^10) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

#print axioms anchor_visibility_positive_part
#print axioms anchor_visibility_residual
#print axioms anchor_visibility_budget
#print axioms anchor_visibility_final_gap

end ResearchVerification
