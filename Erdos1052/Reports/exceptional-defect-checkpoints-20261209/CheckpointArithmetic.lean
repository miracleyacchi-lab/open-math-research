import Mathlib

/- Arithmetic helpers only. Uncompiled, not an official H2 proof. -/
namespace DefectCheckpointDraft

theorem next_height_bound (k h b C : ℕ)
    (hk : k ≤ b) (hh : h ≤ k + C) : k + h ≤ 2*b + C := by
  omega

theorem checkpoint_cap (k b d : ℕ)
    (h : 20*(b+d) < 17*k → k ≤ b) : 17*k ≤ 20*(b+d) := by
  by_contra! hn
  have hb := h hn
  omega

theorem half_gap (g t tail b : ℚ) (hg : b ≤ g)
    (ht : t < b/2) (h : g-t ≤ tail) : b/2 < tail := by
  linarith

end DefectCheckpointDraft
