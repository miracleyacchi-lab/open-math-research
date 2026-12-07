import Mathlib

namespace ResearchVerification

/-- Arithmetic behind the charged-ancestor footprint tail. -/
theorem chargeFootprint_prod_gap (xs : List ℚ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.sum ∧ 1 - xs.sum ≤ (xs.map (fun x => 1 - x)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    constructor
    · simpa only [List.sum_cons] using add_nonneg hx.1 hi.1
    · simp only [List.sum_cons, List.map_cons, List.prod_cons]
      calc
        1 - (x + xs.sum) ≤ (1 - x) * (1 - xs.sum) := by
          nlinarith [mul_nonneg hx.1 hi.1]
        _ ≤ (1 - x) * (xs.map (fun y => 1 - y)).prod :=
          mul_le_mul_of_nonneg_left hi.2 (sub_nonneg.mpr hx.2)

/-- The pure-forest gap at the lower target exponent values. -/
theorem chargeFootprint_numeric_gap :
    (1180591620717411303424 : ℚ) / 600933325557896522919 *
      (1 + 1 / 2^10) * (1 + 1 / 5^41) / 2 < 1 - 1/60 := by
  norm_num

#print axioms chargeFootprint_prod_gap
#print axioms chargeFootprint_numeric_gap

end ResearchVerification
