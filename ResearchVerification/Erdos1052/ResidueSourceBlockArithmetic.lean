import Mathlib

namespace ResearchVerification

/-- A single unit modulo d cannot be balanced by multiples of d. -/
theorem residueSource_not_alone (d x z : ℤ) (hx : ¬ d ∣ x)
    (h : x + d * z = 0) : False := by
  apply hx
  refine ⟨-z, ?_⟩
  calc
    x = -(d * z) := by linarith
    _ = d * (-z) := by ring

/-- Divided product difference is linear in the two divided differences. -/
theorem residueSource_telescope (p q u v : ℤ)
    (hp : p = 1 + 3 * u) (hq : q = 1 + 3 * v) :
    p * q - 1 = 3 * (u + p * v) := by
  rw [hp, hq]
  ring

/-- The marked root identity underlying the all-parity expansion. -/
theorem residueSource_marked (p R J D : ℤ)
    (hp : p + 1 = 3 * J) (hR : R - 1 = 3 * D) :
    p * R + 1 = 3 * (J * R - D) := by
  have hp' : p = 3 * J - 1 := by linarith
  rw [hp']
  nlinarith

/-- A nonzero multiple of a positive modulus has absolute value at least the modulus. -/
theorem residueSource_gap (b x z : ℤ) (hb : 0 < b) (hx : x ≠ 0)
    (heq : x = b * z) : b ≤ |x| := by
  have hz : z ≠ 0 := by
    intro h
    apply hx
    rw [heq, h, mul_zero]
  have hp : 0 < |z| := abs_pos.mpr hz
  have h1 : 1 ≤ |z| := by omega
  rw [heq, abs_mul, abs_of_pos hb]
  nlinarith

end ResearchVerification

#print axioms ResearchVerification.residueSource_not_alone
#print axioms ResearchVerification.residueSource_telescope
#print axioms ResearchVerification.residueSource_marked
#print axioms ResearchVerification.residueSource_gap
