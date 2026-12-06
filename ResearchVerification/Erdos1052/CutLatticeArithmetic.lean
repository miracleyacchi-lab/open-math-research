import Mathlib

namespace ResearchVerification
namespace Erdos1052CutLattice

-- Algebraic helpers only, not the forest construction or original H2.
theorem lattice_determinant (m t x y : ℚ) :
    (m * (1 + x) - t) * (m * (1 + y) - t) -
        (m - t) * (m * (1 + x) * (1 + y) - t) = m * t * x * y := by
  ring

theorem terminal_mass (ua ub uc uu b j : ℕ)
    (hc : 1 ≤ uc) (hj : 1 ≤ j)
    (he : ua * ub = uc * uu + b * j) : b + uu ≤ ua * ub := by
  have h1 : b ≤ b * j := by
    simpa using Nat.mul_le_mul_left b hj
  have h2 : uu ≤ uc * uu := by
    simpa using Nat.mul_le_mul_right uu hc
  omega

theorem normalized_gap (x y c u : ℚ) (hc : 0 < c) (hu : 0 < u)
    (he : (1 + x) * (1 + y) = (1 + c) * (1 + u)) :
    u < x + y + x * y := by
  nlinarith [mul_pos hc hu]

theorem three_petals (d m x y z : ℚ) :
    (d + m * x) * (d + m * y) * (d + m * z) -
        d ^ 2 * (d + m * ((1 + x) * (1 + y) * (1 + z) - 1)) =
    m * (m - d) * d * (x * y + x * z + y * z) +
        m * (m ^ 2 - d ^ 2) * x * y * z := by
  ring

#print axioms lattice_determinant
#print axioms terminal_mass
#print axioms normalized_gap
#print axioms three_petals

end Erdos1052CutLattice
end ResearchVerification
