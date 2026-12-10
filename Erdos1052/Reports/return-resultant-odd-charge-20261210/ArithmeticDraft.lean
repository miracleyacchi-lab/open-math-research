import Mathlib

/- Report-only arithmetic helper. No compiler or kernel result asserted. -/
namespace ResearchVerification.OddCoreChargeDraft

theorem completedCoreGap
    (A T T0 d0 M u v : ℤ)
    (hM : 0 < M) (hA : 0 < A) (hd0 : 0 < d0)
    (hT : T = M*u) (hT0 : T0 = 1+M*v) (hle : T0 ≤ T) :
    (M-1)*A < d0 + A*(T-T0) := by
  have hdiff : T-T0+1 = M*(u-v) := by
    rw [hT, hT0]
    ring
  have hpos : 0 < u-v := by
    by_contra! h
    have hn : M*(u-v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hM) h
    omega
  have hone : (1 : ℤ) ≤ u-v := by omega
  have hmul : M ≤ M*(u-v) := by
    simpa using mul_le_mul_of_nonneg_left hone (le_of_lt hM)
  have hgap : M-1 ≤ T-T0 := by omega
  have hscaled := mul_le_mul_of_nonneg_left hgap (le_of_lt hA)
  nlinarith

end ResearchVerification.OddCoreChargeDraft
