import Mathlib

namespace ResearchVerification

/-- At a positive exact density-one-third budget a single-sided block
cannot supply two first-axis dimensions from one balanced arm list. -/
theorem balancedThreeArm_singleSide (s d : ℤ) (hs : 0 < s)
    (h : d * (2 * s) ≤ 3 * s) : d ≤ 1 := by
  by_contra hn
  have hd : 2 ≤ d := by omega
  have hm : 2 * s ≤ d * s := mul_le_mul_of_nonneg_right hd (le_of_lt hs)
  nlinarith

/-- Neither side alone can supply enough of an exact three-dimensional
budget. This is arithmetic only, not the mixed-arm span theorem. -/
theorem balancedThreeArm_noPureSplit (s d e : ℤ) (hs : 0 < s)
    (hd : d * (2 * s) ≤ 3 * s) (he : e * (2 * s) ≤ 3 * s) : d + e ≤ 2 := by
  have hd' := balancedThreeArm_singleSide s d hs hd
  have he' := balancedThreeArm_singleSide s e hs he
  omega

end ResearchVerification
