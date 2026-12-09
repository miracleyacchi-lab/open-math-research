import Mathlib

namespace ResearchVerification

-- Uncompiled candidate: arithmetic identity used in the incidence proof.
theorem repeatedMark_incidence_budget (u v k S : ℤ)
    (hu : 1 ≤ u) (hv : 0 ≤ v) (hk : 2 ≤ k) (hS : 0 ≤ S) :
    2*u + k + 2*v - 2 ≤ 2*u*v + k*(u+v) + S := by
  by_cases hz : v = 0
  · subst v
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu)]
  · have hv1 : 1 ≤ v := by omega
    have hp : 0 ≤ (u-1)*(v-1) :=
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv1)
    have hq : 0 ≤ k*(u+v-1) := by
      apply mul_nonneg <;> omega
    nlinarith

#print axioms repeatedMark_incidence_budget
end ResearchVerification
