import Mathlib

namespace ResearchVerification

/-- A consecutive cyclic slot allocation never exceeds the edge capacity. -/
theorem component_cyclic_slot_cap (m d f q s : ℕ) (hm : 0 < m)
    (hf : f = m * q + s) (hcap : f ≤ m * d) :
    q ≤ d ∧ (0 < s → q + 1 ≤ d) := by
  constructor
  · by_contra! h
    have hmul : m * (d + 1) ≤ m * q := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_succ] at hmul
    omega
  · intro hs
    by_contra! h
    have hmul : m * d ≤ m * q := Nat.mul_le_mul_left m (by omega)
    omega

/-- Equivalent complement-budget inequality, with signed intermediate counts. -/
theorem component_reserve_compensation (n v N recovery : ℤ) :
    n - v ≥ N - recovery ↔ n - N + recovery ≥ v := by omega

end ResearchVerification

#print axioms ResearchVerification.component_cyclic_slot_cap
#print axioms ResearchVerification.component_reserve_compensation
