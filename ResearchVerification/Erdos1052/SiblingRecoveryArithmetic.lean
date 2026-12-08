import Mathlib

namespace ResearchVerification

/-- A small reduced numerator of a prime value must be one. -/
theorem sibling_recovery_prime_numerator {p u : ℕ}
    (hp : p.Prime) (hdiv : u ∣ p) (hlt : u < p) : u = 1 := by
  rcases (Nat.dvd_prime hp).mp hdiv with h | h
  · exact h
  · omega

/-- Product of row gcd identities with exact denominator balance. -/
theorem sibling_recovery_telescope {ι : Type*} (s : Finset ι)
    (D E m H : ι → ℚ) (C : ℚ)
    (hD : (∏ i ∈ s, D i) ≠ 0)
    (hrow : ∀ i ∈ s, D i * m i = H i * E i)
    (hbal : C * (∏ i ∈ s, E i) = ∏ i ∈ s, D i) :
    C * (∏ i ∈ s, m i) = ∏ i ∈ s, H i := by
  classical
  have hprod : (∏ i ∈ s, D i) * (∏ i ∈ s, m i) =
      (∏ i ∈ s, H i) * (∏ i ∈ s, E i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hrow
  have hcancel : (∏ i ∈ s, D i) * (C * (∏ i ∈ s, m i)) =
      (∏ i ∈ s, D i) * (∏ i ∈ s, H i) := by
    calc
      _ = C * ((∏ i ∈ s, D i) * (∏ i ∈ s, m i)) := by ring
      _ = C * ((∏ i ∈ s, H i) * (∏ i ∈ s, E i)) := by rw [hprod]
      _ = (∏ i ∈ s, H i) * (C * (∏ i ∈ s, E i)) := by ring
      _ = _ := by rw [hbal]; ring
  exact mul_left_cancel₀ hD hcancel

end ResearchVerification

#print axioms ResearchVerification.sibling_recovery_prime_numerator
#print axioms ResearchVerification.sibling_recovery_telescope
