import Mathlib

namespace ResearchVerification

/-- The cell surplus decomposes exactly into the seed and growth surpluses. -/
theorem oneSidedDescent_budget (x y r v s t : ℚ) :
    (s * (t + y + v - 2) - t * y * v) +
      (v * (r - s) - (x - t) * (y * v - s)) =
      s * (x + y - 2) + v * r - x * y * v := by
  ring

/-- A zero-surplus cell in a perfect format must have the global density. -/
theorem oneSidedDescent_perfectDensity (x y z r v s : ℚ)
    (hpos : 0 < x + y - 2)
    (hperfect : r * (x + y + z - 2) = x * y * z)
    (hcell : s * (x + y - 2) + v * r = x * y * v) :
    z * s = v * r := by
  have hprod : (x + y - 2) * (z * s - v * r) = 0 := calc
    _ = z * (s * (x + y - 2) + v * r - x * y * v) -
        v * (r * (x + y + z - 2) - x * y * z) := by ring
    _ = 0 := by rw [hcell, hperfect]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos))

end ResearchVerification
