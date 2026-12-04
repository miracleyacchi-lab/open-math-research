import Mathlib

namespace ResearchVerification

/-- The identical terminal affine word cancels its intercept. -/
theorem correlatedRayDifference (M U b c p q : ℤ)
    (hp : p = M * b - U) (hq : q = M * c - U) :
    p - q = M * (b - c) := by
  rw [hp, hq]
  ring

/-- A common source-order divisor divides the common-multiplier difference. -/
theorem correlatedRayOrderDivisor (D M U b c p q : ℤ)
    (hp : p = M * b - U) (hq : q = M * c - U)
    (hdp : D ∣ p - 1) (hdq : D ∣ q - 1) : D ∣ M * (b - c) := by
  obtain ⟨i, hi⟩ := hdp
  obtain ⟨j, hj⟩ := hdq
  refine ⟨i - j, ?_⟩
  calc
    M * (b - c) = p - q := (correlatedRayDifference M U b c p q hp hq).symm
    _ = (p - 1) - (q - 1) := by ring
    _ = D * (i - j) := by rw [hi, hj]; ring

/-- Square completion for two independent terminal heights sharing one coordinate. -/
theorem correlatedRaySquareIdentity (b₁ b₂ l₁ l₂ x : ℚ) :
    (2 * l₁ * l₂ * x - (b₁ * l₂ + b₂ * l₁))^2 =
      (b₁ * l₂ - b₂ * l₁)^2 + 4 * l₁ * l₂ * ((b₁ - l₁ * x) * (b₂ - l₂ * x)) := by
  ring

/-- The nonzero constant in the signed conic. -/
theorem correlatedRaySignedConic (u d B y eps : ℚ)
    (he : eps^2 = 1) (h : u^2 = d^2 + B * (1 + eps * y + y^2 / 2)) :
    u^2 - B / 2 * (y + eps)^2 = d^2 + B / 2 := by
  rw [h]
  calc
    d^2 + B * (1 + eps * y + y^2 / 2) - B / 2 * (y + eps)^2 =
        d^2 + B - B / 2 * eps^2 := by ring
    _ = d^2 + B / 2 := by rw [he]; ring

/-- The leading and first-order coefficients of two signed roots cannot both match. -/
theorem correlatedRaySignedCoefficients (b c E : ℚ)
    (hb : 0 < b) (_hc : 0 < c) (hs : E = b + c) (hp : E^2 = 2 * b * c) : False := by
  rw [hs] at hp
  nlinarith [mul_pos hb hb, mul_pos _hc _hc]

end ResearchVerification

#print axioms ResearchVerification.correlatedRayDifference
#print axioms ResearchVerification.correlatedRayOrderDivisor
#print axioms ResearchVerification.correlatedRaySquareIdentity
#print axioms ResearchVerification.correlatedRaySignedConic
#print axioms ResearchVerification.correlatedRaySignedCoefficients
