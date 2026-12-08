import Mathlib

namespace ResearchVerification

/-- The two chronological affine words have a difference independent of input. -/
theorem affine_swap_difference (u v x : ℤ) :
    (u * (v * x - 1) - 1) - (v * (u * x - 1) - 1) = v - u := by
  ring

/-- The positive height of a prime power cannot survive a one-unit deficit. -/
theorem translation_order_deficit (h t j : ℕ) (hh : 0 < h)
    (hj : j < t + h) : j - t < h := by
  omega

#print axioms affine_swap_difference
#print axioms translation_order_deficit

end ResearchVerification
