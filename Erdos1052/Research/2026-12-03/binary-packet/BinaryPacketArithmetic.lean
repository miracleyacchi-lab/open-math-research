import Mathlib

/-!
Standalone elementary arithmetic candidates for Erdős 1052 binary packets.
Not a proof of the complete forest reductions or original H2.
Not compiled in the authoring environment.
-/

namespace Erdos1052BinaryPacket

/-- The exact quotient's lower bound is strictly above the geometric leaf bound. -/
theorem denominator_gap (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1 / 4) :
    1 - x + x^2 < 1 - (2 / 3) * x := by
  have h : 0 < x * (1 / 3 - x) := mul_pos hx (by linarith)
  nlinarith only [h]

/-- Cross-multiplied form, avoiding division and infinite products. -/
theorem no_missing_leaf (x f : ℚ) (hx : 0 < x) (hx' : x ≤ 1 / 4)
    (hf : 0 < f) (hl : 1 ≤ f * (1 - x + x^2))
    (hu : f * (1 - (2 / 3) * x) ≤ 1) : False := by
  have h := mul_lt_mul_of_pos_left (denominator_gap x hx hx') hf
  linarith

/-- A pure triple packet has at most one leaf. -/
theorem triple_leaf_count (d l : ℕ) (h : l * (d+1) ≤ 2*d) : l ≤ 1 := by
  by_contra hn
  have hl : 2 ≤ l := by omega
  have hh := Nat.mul_le_mul_right (d+1) hl
  omega

set_option maxRecDepth 10000 in
/-- Every nonzero residue modulo 11 can be negated by a power of 2. -/
theorem mod_eleven_cover : ∀ r : Fin 11, r.val ≠ 0 →
    ∃ j : Fin 10, (2^j.val * r.val + 1) % 11 = 0 := by decide

set_option maxRecDepth 10000 in
/-- Every nonzero residue modulo 13 can be negated by a power of 2. -/
theorem mod_thirteen_cover : ∀ r : Fin 13, r.val ≠ 0 →
    ∃ j : Fin 12, (2^j.val * r.val + 1) % 13 = 0 := by decide

/-- Four small composite controls for the single-leaf argument. -/
theorem small_chain_controls :
    4 * (2^5 - 2 : ℕ) + 1 = 11*11 ∧
    2 * (2^7 - 2 : ℕ) + 1 = 11*23 ∧
    (2^9 - 1 : ℕ) = 7*73 ∧ (2^11 - 1 : ℕ) = 23*89 := by norm_num

/-- Arithmetic final step of the multiplicity estimate. -/
theorem summed_bound (omega X B O : ℕ)
    (hO : O ≤ omega+B*(X+omega)) (hω : omega ≤ X+1) :
    O ≤ X+1+B*(2*X+1) := by
  have hh : X+omega ≤ 2*X+1 := by omega
  have hm := Nat.mul_le_mul_left B hh
  omega

#print axioms denominator_gap
#print axioms no_missing_leaf
#print axioms triple_leaf_count
#print axioms mod_eleven_cover
#print axioms mod_thirteen_cover
#print axioms small_chain_controls
#print axioms summed_bound

end Erdos1052BinaryPacket
