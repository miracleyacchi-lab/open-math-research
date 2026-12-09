import Mathlib

/- Uncompiled auxiliary arithmetic, not a formal proof of original H2. -/
namespace WeightedCutArithmeticDraft

theorem product_nonzero {ι : Type*} (s : Finset ι) (a : ι → ZMod 5)
    (ha : ∀ i ∈ s, a i ≠ 0) : s.prod a ≠ 0 := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro ha
    rw [Finset.prod_insert hi]
    exact mul_ne_zero (ha i (Finset.mem_insert_self i s))
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

theorem weighted_reservoir_bound (base gain mass absolute cap cost : ℕ)
    (hpos : 0 < mass) (hlarge : (gain - 1) * base < absolute)
    (hnorm : absolute * mass ≤ cap * cost) :
    (gain - 1) * base * mass < cap * cost := by
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlarge hpos) hnorm

end WeightedCutArithmeticDraft
