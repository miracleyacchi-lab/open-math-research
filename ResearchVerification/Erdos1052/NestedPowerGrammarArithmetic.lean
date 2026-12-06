import Mathlib

namespace ResearchVerification
namespace Erdos1052NestedPowerGrammar

-- Elementary identities only; not the S-unit theorem or H2.
theorem affine_concat (a b c d x : ℚ) :
    c * (a * x - b) - d = c * a * x - (c * b + d) := by
  ring

theorem affine_two_copies (a b x : ℚ) :
    a * (a * x - b) - b = a ^ 2 * x - (a + 1) * b := by
  ring

theorem concat_term_count (p₁ d₁ p₂ d₂ : ℕ) :
    p₁ * d₂ + p₂ * d₁ + d₁ * d₂ ≤ (p₁ + d₁) * (p₂ + d₂) := by
  calc
    p₁ * d₂ + p₂ * d₁ + d₁ * d₂ ≤
        p₁ * d₂ + p₂ * d₁ + d₁ * d₂ + p₁ * p₂ := by omega
    _ = (p₁ + d₁) * (p₂ + d₂) := by ring

theorem mixed_valuation_budget (n h s r c u v : ℤ)
    (hu : n + s - 2 * r ≤ u) (hv : v ≤ h + s)
    (hc : u - v ≤ c) : n - h ≤ c + 2 * r := by
  omega

#print axioms affine_concat
#print axioms affine_two_copies
#print axioms concat_term_count
#print axioms mixed_valuation_budget

end Erdos1052NestedPowerGrammar
end ResearchVerification
