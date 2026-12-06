import Mathlib

namespace ResearchVerification
namespace MinimumSourceStep

theorem affine_step (A B D m p q : ℕ)
    (h : A * B = p + D) (hq : q + 1 = m * p) :
    (m * A) * B = q + (m * D + 1) := by
  calc
    (m * A) * B = m * (A * B) := by ring
    _ = m * (p + D) := by rw [h]
    _ = q + (m * D + 1) := by rw [Nat.mul_add, ← hq]; ring

theorem intercept_step (G D m : ℕ) (h : D + 1 ≤ 2 * G)
    (hm : 2 ≤ m) : m * D + 2 ≤ 2 * (m * G) := by
  have hh := Nat.mul_le_mul_left m h
  nlinarith only [hh, hm]

theorem small_residue_resonance (b r s : ℕ) (hr : r < b)
    (hs : s < b) (h : r % b = s % b) : r = s := by
  simpa only [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using h

theorem even_factors_not_twice_odd (c a b u : ℕ)
    (hc : 2 ∣ c) (ha : 2 ∣ a) (hu : u % 2 = 1) :
    c * a * b ≠ 2 * u := by
  obtain ⟨c0, rfl⟩ := hc
  obtain ⟨a0, rfl⟩ := ha
  intro h
  have h2 : u = 2 * (c0 * a0 * b) := by nlinarith only [h]
  omega

end MinimumSourceStep
end ResearchVerification

#print axioms ResearchVerification.MinimumSourceStep.affine_step
#print axioms ResearchVerification.MinimumSourceStep.intercept_step
#print axioms ResearchVerification.MinimumSourceStep.small_residue_resonance
#print axioms ResearchVerification.MinimumSourceStep.even_factors_not_twice_odd
