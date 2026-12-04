import Mathlib

namespace ResearchVerification

/-- Cancellation of the strict-ancestor height in the two-sign cut budget.
The last two integer variables represent the already rounded logarithmic charges. -/
theorem twoSignFrontierOffPath (n H A HU I nu d W WU : ℤ)
    (hpartition : A + HU + I = H)
    (hsource : n = H + W)
    (hcut : A + d + HU - nu + WU ≤ n) :
    d ≤ I + nu + W - WU := by
  omega

/-- Adding a unit-height vertex costs only an additive two, rather than doubling. -/
theorem twoSignCoreUnitGrowth (G C M : ℤ)
    (hm : 1 ≤ M) (hg : G ≤ C * M) :
    G + 2 ≤ (C + 2) * M := by
  have h₂ : 2 ≤ 2 * M := by omega
  calc
    G + 2 ≤ C * M + 2 * M := by omega
    _ = (C + 2) * M := by ring

/-- One larger-height exposure can at most double the potential. -/
theorem twoSignCoreLargeGrowth (G C M : ℤ) (hg : G ≤ C * M) :
    2 * G ≤ C * (2 * M) := by
  calc
    2 * G ≤ 2 * (C * M) := by omega
    _ = C * (2 * M) := by ring

/-- Exact rational constants for the removal of the small-precision cut restriction. -/
theorem twoSignFrontierConstants :
    (313 : ℚ) / 160 * (65 / 64) < 2 ∧
    (3 : ℚ) / 4 * (313 / 160) * (65 / 64) / (1 - 1 / 4) < 2 ∧
    (313 : ℚ) / 160 * (65 / 64) / (1 - 1 / 256) < 2 ∧
    (3 : ℚ) / 4 * (313 / 160) * (65 / 64) / (1 - 1 / 16) < 2 ∧
    (313 : ℚ) / 160 * (65 / 64) / (2 - 1 / 2) < 2 := by
  norm_num

end ResearchVerification

#print axioms ResearchVerification.twoSignFrontierOffPath
#print axioms ResearchVerification.twoSignCoreUnitGrowth
#print axioms ResearchVerification.twoSignCoreLargeGrowth
#print axioms ResearchVerification.twoSignFrontierConstants
