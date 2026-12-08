import Mathlib

namespace ResearchVerification.Friedland

/-- Six scalar quotient equations of the actual two-block, three-slice cross
map. Explicit rational inverse; uncompiled draft (2026-12-09). -/
theorem threeSliceCrossQuotient (z Q11 Q12 Q21 Q22 Q31 Q32 : ℂ)
    (hz : z ≠ 0) (h1 : 1 + z ≠ 0) (h2 : 2 + 3 * z ≠ 0) :
    ∃ v10 v11 v20 v21 p q : ℂ,
      (1 + z) * v11 + z * q = Q11 ∧
      z * v21 + z * q = Q12 ∧
      z * v10 + z * p = Q21 ∧
      (1 + z) * v20 + z * p = Q22 ∧
      z * (v10 - v11) + (1 + z) * (p - q) = Q31 ∧
      z * (v20 - v21) + (1 + z) * (p - q) = Q32 := by
  let L := (1 + z) * (Q31 - Q21) + z * Q11
  let R := (1 + z) * (Q32 + Q12) - z * Q22
  let D := z * (2 + 3 * z)
  let p := ((1 + 2 * z) * R - (1 + z) * L) / D
  let q := ((1 + z) * R - (1 + 2 * z) * L) / D
  have hD : D ≠ 0 := mul_ne_zero hz h2
  refine ⟨Q21 / z - p, (Q11 - z * q) / (1 + z),
    (Q22 - z * p) / (1 + z), Q12 / z - q, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp [p, q, D, L, R]
    field_simp [hz, h1, h2, hD] <;> ring

/-- The ceiling bracket for every positive g, written without division. -/
theorem threeSliceCeilBracket (g : ℤ) (hg : 1 ≤ g) :
    (3*g-1)*(4*g+1) < 12*g^2 ∧ 12*g^2 ≤ (3*g)*(4*g+1) := by
  constructor <;> nlinarith

/-- The maximum explicit integer entry g is strictly below the target D. -/
theorem threeSliceEntryBound (g : ℤ) (hg : 1 ≤ g) :
    g < 6*(2*g)^2+1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ g by omega)]

#print axioms threeSliceCrossQuotient
#print axioms threeSliceCeilBracket
#print axioms threeSliceEntryBound

end ResearchVerification.Friedland
