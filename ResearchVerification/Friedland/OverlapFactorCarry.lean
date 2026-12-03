import Mathlib

namespace ResearchVerification.Friedland

-- Auxiliary candidate only. No formal claim about the original tensor conjecture.
theorem overlapCoprimeRelation {R : Type*} [CommRing R]
    {p q u v : R} (hc : IsCoprime p q) (h : p * u + q * v = 0) :
    q ∣ u ∧ p ∣ v := by
  obtain ⟨a, b, hab⟩ := hc
  constructor
  · refine ⟨b * u - a * v, ?_⟩
    calc
      u = (a * p + b * q) * u := by rw [hab, one_mul]
      _ = q * (b * u - a * v) := by linear_combination a * h
  · refine ⟨a * v - b * u, ?_⟩
    calc
      v = (a * p + b * q) * v := by rw [hab, one_mul]
      _ = p * (a * v - b * u) := by linear_combination b * h

theorem overlapDimensionIdentity (h d v : ℤ) (hv : v = h - d) :
    h + d = 2 * d + v := by omega

theorem overlapRowExponent (L C b η : ℤ) :
    2 * L + C - η + (b - 1) * η = 2 * L + C + (b - 2) * η := by ring

theorem overlapClusterBudget (e q m s n B Bs : ℕ) (he : e = q * m + s) :
    q * (m * n + B) + (s * n + Bs) = e * n + q * B + Bs := by
  rw [he]
  ring

theorem overlapPairInterval (B v L j : ℤ)
    (_hv : 2 ≤ v) (_hl : 1 ≤ L) (hL : L ≤ v) (hd : L ≤ B-v)
    (hj : 0 ≤ j) (hj' : j < L) :
    0 ≤ j ∧ j < B-v ∧ B-v ≤ B-L+j ∧ B-L+j < B ∧
    v ≤ B-L+j := by omega

#print axioms overlapCoprimeRelation
#print axioms overlapDimensionIdentity
#print axioms overlapRowExponent
#print axioms overlapClusterBudget
#print axioms overlapPairInterval

end ResearchVerification.Friedland
