import Mathlib

namespace ResearchVerification.Friedland

/-- Exact elimination of a duplicated cross evaluation, with distinct weights. -/
theorem cyclicDuplicateEquiv {F : Type*} [Field F]
    (x y e t s : F) (he : e ≠ 0) (hts : t ≠ s) :
    (x + e * t * y = 0 ∧ x + e * s * y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hdiff : e * (t - s) * y =
        (x + e * t * y) - (x + e * s * y) := by ring
    have hz : e * (t - s) * y = 0 := by rw [hdiff, h₁, h₂, sub_zero]
    have hy : y = 0 := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero he (sub_ne_zero.mpr hts))
    exact ⟨by simpa [hy] using h₁, hy⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Own-carry cross rows have zero primary term. -/
theorem cyclicZeroEquiv {F : Type*} [Field F]
    (e t y : F) (he : e ≠ 0) (ht : t ≠ 0) : e*t*y = 0 ↔ y = 0 := by
  constructor
  · intro hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero he ht)
  · intro hy
    simp [hy]

/-- Duplicate plus zero rows supply exactly q(q+1) transfer evaluations. -/
theorem cyclicTransferCount (q : ℤ) : q*(q-1)+2*q=q*(q+1) := by ring

/-- Residual row/column budget is exactly the original tangent slack. -/
theorem cyclicResidualBudget (c k h δ q w B : ℤ)
    (hd : δ=q*h+w) (hB : B=k-c*q) : B*h-c*w=k*h-c*δ := by
  rw [hB, hd]
  ring

/-- If the residual budget is nonnegative, w is nonnegative, and h,c positive,
    a negative number of residual bins is impossible. -/
theorem cyclicResidualNonneg (c h w B : ℤ)
    (hc : 0 ≤ c) (hh : 0 < h) (hw : 0 ≤ w) (hb : c*w ≤ B*h) : 0 ≤ B := by
  have hcw : 0 ≤ c*w := mul_nonneg hc hw
  by_contra hn
  have hneg : B < 0 := lt_of_not_ge hn
  have hp : B*h < 0 := mul_neg_of_neg_of_pos hneg hh
  linarith

/-- The local witness has enough first-axis coordinates in the critical range.
    q+1 <= ab/(a+2b-2) is the rational inequality obtained from the ceiling. -/
theorem cyclicLocalMarkBound (a b q : ℚ)
    (ha : 2 < a) (hb : 0 < b) (hq : 0 ≤ q)
    (h : (q+1)*(a+2*b-2) ≤ a*b) : 2*q+2 < a := by
  have hpos : 0 < a-2 := by linarith
  have hp : 0 < (q+1)*(a-2) := mul_pos (by linarith) hpos
  have hh : (2*q+2)*b < a*b := by nlinarith [h,hp]
  by_contra hn
  have hn' : 0 ≤ 2*q+2-a := by linarith
  have hprod : 0 ≤ (2*q+2-a)*b := mul_nonneg hn' hb.le
  nlinarith

/-- After cross-node elimination, the pair quotient retains exactly the same slack. -/
theorem cyclicPairResidualBudget (δ L h : ℤ) :
    L*(h-2*(L+1))-2*(δ-L*(L+1)) = L*h-2*δ := by ring

#print axioms cyclicDuplicateEquiv
#print axioms cyclicZeroEquiv
#print axioms cyclicTransferCount
#print axioms cyclicResidualBudget
#print axioms cyclicResidualNonneg
#print axioms cyclicLocalMarkBound
#print axioms cyclicPairResidualBudget

end ResearchVerification.Friedland
