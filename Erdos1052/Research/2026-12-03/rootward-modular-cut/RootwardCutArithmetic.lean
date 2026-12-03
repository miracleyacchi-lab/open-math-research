import Mathlib

/-! Elementary arithmetic candidates for the rootward modular cut.
These declarations have not been compiled in this environment.
They are NOT a formal proof of Erdős 1052 H2. -/

namespace Erdos1052RootwardCut

theorem active_unit {m z : ℤ} (hm : 2 ≤ m) (hz : z ≠ 0)
    (hu : m*z-1 = 1 ∨ m*z-1 = -1) : m = 2 ∧ z = 1 := by
  rcases hu with h | h
  · have hp : m*z = 2 := by omega
    have hzpos : 0 < z := by
      by_contra! hneg
      have hnp : m*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
      omega
    have hle : m ≤ m*z := by
      have h1 : 1 ≤ z := by omega
      simpa using mul_le_mul_of_nonneg_left h1 (show 0 ≤ m by omega)
    have hm2 : m = 2 := by omega
    subst m
    exact ⟨rfl, by omega⟩
  · have hp : m*z = 0 := by omega
    exact (mul_ne_zero (show m ≠ 0 by omega) hz hp).elim

theorem active_congr (m z z' d : ℤ) (h : d ∣ z-z') :
    d ∣ (m*z-1)-(m*z'-1) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨m*k, ?_⟩
  calc
    (m*z-1)-(m*z'-1) = m*(z-z') := by ring
    _ = m*(d*k) := by rw [hk]
    _ = d*(m*k) := by ring

theorem blocked_congr (m z d : ℤ) (h : d ∣ m) :
    d ∣ (m*z-1)-(-1) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*z, ?_⟩
  rw [hk]
  ring

end Erdos1052RootwardCut
