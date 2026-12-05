import Mathlib

namespace ResearchVerification

/-- The integer affine square-root separation used for two common subtrees. -/
theorem sharedCoreAffine_strictGap (r A B C D t N : ℤ)
    (hr : 1 < r) (ht : 1 ≤ t)
    (hB : 0 ≤ B) (hBA : B < A) (hD : 0 ≤ D) (hDC : D < C)
    (hf : A * r - B = N + 1) (hg : C * r - D = t * N + 1)
    (hne : C ≠ t * A) : r * r - 1 < t * N + t := by
  have ht0 : 0 ≤ t := by omega
  have htp : 0 < t := by omega
  have hr0 : 0 ≤ r := by omega
  have hr1 : 0 ≤ r - 1 := by omega
  have hEq : (C - t * A) * r = D + 1 - t * (B + 1) := by
    calc
      (C - t * A) * r = (C * r - D) - t * (A * r - B) + D - t * B := by ring
      _ = D + 1 - t * (B + 1) := by rw [hf, hg]; ring
  have ha : A * (r - 1) < N + 1 := by nlinarith [hf]
  have hc : C * (r - 1) < t * N + 1 := by nlinarith [hg]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 1 ≤ t * A - C := by omega
    have hm := mul_le_mul_of_nonneg_right hpos hr0
    have hb : B + 1 ≤ A := by omega
    have hb' := mul_le_mul_of_nonneg_left hb ht0
    have hbound : r + 1 ≤ t * A := by nlinarith [hm, hb', hEq]
    have hm' := mul_le_mul_of_nonneg_right hbound hr1
    have hs := mul_lt_mul_of_pos_left ha htp
    nlinarith [hm', hs]
  · have hpos : 1 ≤ C - t * A := by omega
    have hm := mul_le_mul_of_nonneg_right hpos hr0
    have hb : 1 ≤ B + 1 := by omega
    have hb' := mul_le_mul_of_nonneg_left hb ht0
    have hbound : r + 1 ≤ C := by nlinarith [hm, hb', hEq]
    have hm' := mul_le_mul_of_nonneg_right hbound hr1
    nlinarith [hm', hc]

#print axioms sharedCoreAffine_strictGap

end ResearchVerification
