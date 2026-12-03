import Mathlib

/-! Candidate arithmetic core only. No kernel run in this environment. -/
namespace Erdos1052SourceHeight

theorem five_step {k c z : ℕ} (hk : 0 < k) (hc : 0 < c)
    (hz : 0 < z) (hzcap : z ≤ 2 * k) :
    k * (c * z - 1) < 2 * c * k * k := by
  have hcz : 0 < c * z := Nat.mul_pos hc hz
  have hlt : c * z - 1 < c * z := by omega
  calc
    k * (c * z - 1) < k * (c * z) := Nat.mul_lt_mul_of_pos_left hlt hk
    _ ≤ k * (c * (2 * k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzcap)
    _ = 2 * c * k * k := by ring

#print axioms five_step
end Erdos1052SourceHeight
