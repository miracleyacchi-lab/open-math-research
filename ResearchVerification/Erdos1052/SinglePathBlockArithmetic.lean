import Mathlib

namespace ResearchVerification.Erdos1052.SinglePathBlockArithmetic

/-- Arithmetic endpoint relation for a pure bottom-attached path. -/
theorem endpoint_intercept (C R p a S B : ℕ)
    (hOld : C * R = 2 ^ a + 1)
    (hNew : C * p = 2 ^ (a + S) + 1)
    (hPath : p + B = 2 ^ S * R) : C * B + 1 = 2 ^ S := by
  have h := congrArg (fun n : ℕ => C * n) hPath
  rw [mul_add, hNew] at h
  have hR : C * (2 ^ S * R) = 2 ^ (a + S) + 2 ^ S := by
    calc
      C * (2 ^ S * R) = 2 ^ S * (C * R) := by ac_rfl
      _ = 2 ^ S * (2 ^ a + 1) := by rw [hOld]
      _ = 2 ^ (a + S) + 2 ^ S := by rw [mul_add, mul_one, ← pow_add, Nat.add_comm S a]
  rw [hR] at h
  omega

/-- Every nonzero residue has an eleven-divisible member in ten doubling steps. -/
theorem eleven_cycle_table (r : ℕ) (h0 : 0 < r) (h11 : r < 11) :
    ∃ i : Fin 10, (1 + 2 ^ (i.val + 1) * r) % 11 = 0 := by
  interval_cases r <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ |
      exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ |
      exact ⟨9, by decide⟩

end ResearchVerification.Erdos1052.SinglePathBlockArithmetic

#print axioms ResearchVerification.Erdos1052.SinglePathBlockArithmetic.endpoint_intercept
#print axioms ResearchVerification.Erdos1052.SinglePathBlockArithmetic.eleven_cycle_table
