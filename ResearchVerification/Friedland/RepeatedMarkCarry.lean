import Mathlib

namespace ResearchVerification.Friedland

/-- Dividing out the nonzero deformation parameter and difference of slopes
    recovers the auxiliary coordinate constraint. -/
theorem repeatedMarkConstraint {F : Type*} [Field F]
    (u z ε t s : F) (he : ε ≠ 0) (hst : s ≠ t)
    (hm : u + ε * t * z = 0) :
    u + ε * s * z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hprod : (ε * (s - t)) * z = 0 := by
      calc
        (ε * (s - t)) * z = (u + ε * s * z) - (u + ε * t * z) := by ring
        _ = 0 := by simp [h, hm]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero he (sub_ne_zero.mpr hst))
  · intro hz
    simpa [hz] using hm

/-- The number of saturated extra coordinate constraints stays constant. -/
theorem repeatedMarkRootCount (a b g : ℕ) (ha : 1 ≤ a)
    (hg : 1 ≤ g) (hb : g ≤ b) :
    (b - g) + (a - 1) + (g - 1) = a + b - 2 := by omega

/-- Length of the overlap of shifted progression blocks, plus two cross roots. -/
theorem repeatedMarkOverlapCount (a v : ℕ) (hv : 2 ≤ v)
    (ha : v + 2 ≤ a) :
    1 ≤ (a - 3) - (v - 2) ∧
    (a - 3) - ((a - 3) - (v - 2)) + 2 = v := by omega

/-- Integer dimension identity for the pair quotient. -/
theorem repeatedMarkPairBudget (h δ v K : ℤ)
    (hv : v = h - δ) (hK : K = h + δ) :
    K - 2 * δ = v := by linarith

#print axioms repeatedMarkConstraint
#print axioms repeatedMarkRootCount
#print axioms repeatedMarkOverlapCount
#print axioms repeatedMarkPairBudget

end ResearchVerification.Friedland
