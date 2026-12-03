import Mathlib

/-! Uncompiled arithmetic candidates for the forced-leaf interval proof.
These are not a formalization of the complete forest argument or original H2. -/
namespace Erdos1052ForcedLeafInterval

theorem affine_collision {R : Type*} [CommRing R] {x y : R}
    (hx : x = -1) (hy : (2 : R) * y = 1) :
    1 + y * (x - 1) = 0 := by
  rw [hx]
  calc
    1 + y * (-1 - 1) = 1 - 2 * y := by ring
    _ = 0 := by rw [hy]; ring

theorem envelope_expansion (y a b : ℚ) :
    (1 + y) * (1 - a * y) * (1 - b * y) =
      1 + (1 - a - b) * y + (a * b - a - b) * y^2 + a * b * y^3 := by
  ring

end Erdos1052ForcedLeafInterval
