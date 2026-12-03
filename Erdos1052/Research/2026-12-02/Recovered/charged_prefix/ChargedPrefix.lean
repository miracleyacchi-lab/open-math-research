import Mathlib

namespace Erdos1052ChargedPrefix

-- Arithmetic kernel only; the prefix and forest bridge is a paper proof.
-- Not compiled in the present runtime.
theorem five_cost_cap (z t c r : ℕ)
    (hr : r < 5 ^ (c + 1)) (ht : 5 ^ t ≤ r * 5 ^ z) :
    t ≤ z + c := by
  by_contra! h
  have hp : 5 ^ (z + c + 1) ≤ 5 ^ t :=
    Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (by omega)
  have hz : 0 < (5 : ℕ) ^ z := by positivity
  have hm : r * 5 ^ z < 5 ^ (c + 1) * 5 ^ z :=
    Nat.mul_lt_mul_of_pos_right hr hz
  rw [show z + c + 1 = c + 1 + z by omega, pow_add] at hp
  omega

#print axioms five_cost_cap
end Erdos1052ChargedPrefix
