import Mathlib

namespace ResearchVerification.Friedland

/-- Normalized monomial priorities select the unique lowest term at zero.
This is the algebraic evaluation lemma, not the geometric limit proof. -/
theorem priority_uniqueLeading {K : Type*} [Field K] {n : ℕ}
    (e : Fin n → ℕ) (v : Fin n → K) (j : Fin n)
    (hj : e j = 0) (hi : ∀ i, i ≠ j → 0 < e i) :
    ∑ i, (0 : K) ^ (e i) * v i = v j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    simp [zero_pow (Nat.ne_of_gt (hi i hij))]
  · simp

/-- Group capacity after omissions in the cyclic assignment. -/
theorem priority_omissionCapacity (a n k : ℤ) :
    a-k-(a-(n-1)*k)=(n-2)*k := by ring

/-- Exact residual dimension budget. -/
theorem priority_residualBudget (a d H c : ℤ)
    (hc : H*c=d*(a+d+H-2)) :
    H*(c-d)=d*d+d*(a-2) := by
  linear_combination hc

/-- Slack in the rank-ad dimension count, with b=d+H. -/
theorem priority_dimensionSlack (a d H c : ℤ) :
    (a*d)*(a+d+H+c-2)-a*(d+H)*c =
      a*(d*(a+d+H-2)-H*c) := by ring

/-- For a fixed hole, the number of forced distinct nonown labels fits. -/
theorem priority_forcedLoad (d D S C Smax : ℤ)
    (hd : 1 ≤ d) (hD : D ≤ d) (hS : S ≤ Smax)
    (hC : d*(d-1)+Smax ≤ C) :
    (d-1)*D+S ≤ C := by
  have h := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hd)
  nlinarith only [h, hS, hC]

#print axioms priority_uniqueLeading
#print axioms priority_omissionCapacity
#print axioms priority_residualBudget
#print axioms priority_dimensionSlack
#print axioms priority_forcedLoad

end ResearchVerification.Friedland
