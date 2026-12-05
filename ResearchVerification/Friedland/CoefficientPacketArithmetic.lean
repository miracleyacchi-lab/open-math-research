import Mathlib

namespace ResearchVerification.Friedland

/-- A coefficient-aware packet has a square scalar system. -/
theorem coefficientPacketSquare (k v m : ℤ) :
    k * v - (k - m) = k * (v - 1) + m := by
  ring

/-- Shared rows or columns reduce the total coordinate footprint. -/
theorem sunflowerFootprint (k T x : ℤ) :
    T + (T - (k - 1) * x) = 2 * T - (k - 1) * x := by
  ring

/-- Repeated crossing cells strictly exceed distinct-cell capacity at a perfect budget. -/
theorem sunflowerDistinctGap (E x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    E - x * y < E := by
  have h := mul_pos hx hy
  linarith

/-- The explicit overlapping half-half family has exact dimension budget. -/
theorem sunflowerPerfectFamily (v : ℤ) :
    (5 * v * (7 * v - 10)) * (8 * v + (10 * v - 10) + (14 * v - 20) - 2) =
      (8 * v) * (10 * v - 10) * (14 * v - 20) := by
  ring

/-- The two overlap directions and the smaller normal space fit the family budget. -/
theorem sunflowerFamilyQuota (v m : ℤ) (hv : 21 ≤ v) (hm : 2 * m = 5 * v - 1) :
    2 * v + 10 ≤ m ∧ 20 * v ≤ m * (m + 1) - (9 * v - 6) := by
  have hfit : 2 * v + 10 ≤ m := by omega
  have hm0 : 0 ≤ m := by omega
  have hm14 : 0 ≤ m - 14 := by omega
  have hp := mul_nonneg hm0 hm14
  exact ⟨hfit, by nlinarith⟩

end ResearchVerification.Friedland
