import Mathlib

namespace ResearchVerification

/-- The exact quarter-gap and two-thirds-tail budget used for a finite frontier. -/
theorem sharedFrontierGapContradiction (δ x e t : ℚ)
    (hδ : 0 < δ) (hx : δ ≤ x) (htri : x ≤ e + t)
    (he : e ≤ δ / 4) (ht : t ≤ 2 * δ / 3) : False := by
  linarith only [hδ, hx, htri, he, ht]

/-- If a proper product is separated by an integral denominator, the
remaining denominator must pay for the minimum omitted height.
This is the division-free arithmetic of the finite nested-pair estimate. -/
theorem properProductGapBudget (D v A B C P gap : ℚ)
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hlo : 1 ≤ D * v * A * gap)
    (hhi : A * B * gap ≤ C * P) :
    B ≤ D * v * C * P := by
  have h₁ := mul_le_mul_of_nonneg_right hlo hB
  have h₂ := mul_le_mul_of_nonneg_left hhi (mul_nonneg hD hv)
  calc
    B ≤ (D * v * A * gap) * B := by simpa only [one_mul] using h₁
    _ = (D * v) * (A * B * gap) := by ring
    _ ≤ (D * v) * (C * P) := h₂
    _ = D * v * C * P := by ring

/-- Product increment telescope for two coordinates. -/
theorem nestedRayTwoProductStep (x y u v z : ℚ) :
    z * (x * y - u * v) =
      z * (x - u) * y + u * (z * (y - v)) := by
  ring

end ResearchVerification

#print axioms ResearchVerification.sharedFrontierGapContradiction
#print axioms ResearchVerification.properProductGapBudget
#print axioms ResearchVerification.nestedRayTwoProductStep
