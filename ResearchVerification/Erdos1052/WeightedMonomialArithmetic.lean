import Mathlib

namespace ResearchVerification
namespace Erdos1052

/-- One of the two interior integer shifts gives a height gap for spread three. -/
theorem spread_three_height_gap (w0 w1 w2 w3 d : ℕ)
    (_h0 : d ≤ w0) (_h3 : d ≤ w3) (hm : 2 * d ≤ w1 + w2) :
    (w0 + d ≤ w0 + w1 + w2 + w3 ∧
      w2 + 2 * w3 + d ≤ w0 + w1 + w2 + w3) ∨
    (w3 + d ≤ w0 + w1 + w2 + w3 ∧
      2 * w0 + w1 + d ≤ w0 + w1 + w2 + w3) := by
  omega

/-- Weight identity for a rational monomial ratio after removing powers of two. -/
theorem weighted_monomial_height_identity (a b : ℕ) :
    2 * max a b = a + b + (a - b) + (b - a) := by
  omega

end Erdos1052
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.spread_three_height_gap
#print axioms ResearchVerification.Erdos1052.weighted_monomial_height_identity
