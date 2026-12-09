import Mathlib

namespace ResearchVerification

-- Arithmetic consequence only; not the cyclotomic density theorem or H2.
theorem packet_density_count_bound (t low P : ℕ)
    (hlo : t ≤ 2 * (low + 1)) (hhi : 4 * low ≤ 4 * P + t) :
    t ≤ 4 * (P + 1) := by
  omega

end ResearchVerification

#print axioms ResearchVerification.packet_density_count_bound
