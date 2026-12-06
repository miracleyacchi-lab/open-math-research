import Mathlib

namespace ResearchVerification

/-- Assigning t of n rows to smaller remaining corank e cannot increase the cap. -/
theorem groupedRemainder_onehot_le (n t d e : ℕ) (ht : t ≤ n) (he : e ≤ d) :
    (n - t) * d + t * e ≤ n * d := by
  calc
    (n - t) * d + t * e ≤ (n - t) * d + t * d :=
      Nat.add_le_add_left (Nat.mul_le_mul_left t he) _
    _ = n * d := by rw [← Nat.add_mul, Nat.sub_add_cancel ht]

/-- Divisibility and a strict cap exclude positive corank. -/
theorem groupedRemainder_divisible_zero (g δ cap : ℕ)
    (hd : g ∣ δ) (hc : δ ≤ cap) (hg : cap < g) : δ = 0 := by
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => simp [hk]
  | succ k =>
    rw [hk, Nat.mul_succ] at hc
    omega

end ResearchVerification
