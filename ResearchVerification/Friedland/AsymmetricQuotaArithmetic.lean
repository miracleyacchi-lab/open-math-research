import Mathlib

namespace ResearchVerification.Friedland

/-- Lower bound for the independent-owner parity obstruction. -/
theorem asymmetricQuotaParityBound (n S O B : ℤ)
    (h₁ : B ≥ O - 2*S) (h₂ : B + O ≥ 2*n) : B ≥ n-S := by
  linarith

/-- A perfect square-format count with a reduced denominator gives u² ∣ r.
The Bezout identity is written explicitly to avoid an API-dependent gcd lemma. -/
theorem perfectReducedNumerator (s g u v r p q : ℤ)
    (hbez : p*u + q*(u+v) = 1)
    (hperfect : r*(u+v) = s*g*u^2) : u^2 ∣ r := by
  refine ⟨p^2*r + (2*p*q*u+q^2*(u+v))*s*g, ?_⟩
  calc
    r = r*(p*u+q*(u+v))^2 := by rw [hbez] <;> ring
    _ = p^2*r*u^2 + (2*p*q*u+q^2*(u+v))*(r*(u+v)) := by ring
    _ = u^2*(p^2*r + (2*p*q*u+q^2*(u+v))*s*g) := by rw [hperfect] <;> ring

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.asymmetricQuotaParityBound
#print axioms ResearchVerification.Friedland.perfectReducedNumerator
