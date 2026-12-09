import Mathlib
namespace ResearchVerification
theorem twoArm_multiplier_bound (B z z' m : ℕ)
    (hz : 1 ≤ z) (hz' : z' < B) (he : m * z = B + z') : m < 2 * B := by
  have hle : m ≤ m * z := by
    simpa using Nat.mul_le_mul_left m hz
  omega
theorem twoArm_unique_predecessor (m d n e : ℕ)
    (h : m * d = n * e) (hd : d.Coprime n) (he : e.Coprime m) : d = e := by
  have h1 : d ∣ n * e := h ▸ dvd_mul_left d m
  have h2 : e ∣ m * d := h.symm ▸ dvd_mul_left e n
  exact Nat.dvd_antisymm (hd.dvd_of_dvd_mul_left h1) (he.dvd_of_dvd_mul_left h2)
end ResearchVerification
#print axioms ResearchVerification.twoArm_multiplier_bound
#print axioms ResearchVerification.twoArm_unique_predecessor
