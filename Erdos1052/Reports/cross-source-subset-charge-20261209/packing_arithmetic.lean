import Mathlib

/-! Uncompiled arithmetic helper; not an official H2 proof. -/
namespace Erdos1052Research.CrossSourceSubsetCharge

theorem rectangular_packing_contradiction {K L r s : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hr : r + 1 = 2 * L)
    (hs : s + 1 = 2 * K)
    (h : (r + 1) * (s + 1) ≤ r * K + s * L + 1) : False := by
  have hp : (r + 1) * (s + 1) = 4 * K * L := by
    rw [hr, hs]
    ring
  have h1 : r * K + K = 2 * K * L := by
    calc
      r * K + K = (r + 1) * K := by ring
      _ = 2 * K * L := by rw [hr]; ring
  have h2 : s * L + L = 2 * K * L := by
    calc
      s * L + L = (s + 1) * L := by ring
      _ = 2 * K * L := by rw [hs]
  have h3 : 4 * K * L = 2 * (2 * K * L) := by ring
  omega

end Erdos1052Research.CrossSourceSubsetCharge
