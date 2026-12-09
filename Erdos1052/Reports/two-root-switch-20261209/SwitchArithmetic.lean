import Mathlib

/- Uncompiled elementary arithmetic draft; not the official H2 proof. -/
namespace TwoRootSwitchDraft

theorem cofactor_identity (A q V d d' H : ℤ)
    (hQ : A * q = H * V + d) (hA : A = H * d - d') :
    (d * q - V) * A = d^2 + d' * V := by
  calc
    (d * q - V) * A = d * (A * q) - V * A := by ring
    _ = d^2 + d' * V := by rw [hQ, hA]; ring

theorem two_step_residue (H J q r C d d₂ M : ℤ)
    (hH : M ∣ H) (hJ : M ∣ J)
    (hd : d₂ = H * J * d - C * (H * q + J * r - 1)) :
    M ∣ d₂ - C := by
  obtain ⟨u, hu⟩ := hH
  obtain ⟨v, hv⟩ := hJ
  refine ⟨M * u * v * d - C * (u * q + v * r), ?_⟩
  rw [hd, hu, hv]
  ring

theorem eq_of_small_residue {M x y : ℤ}
    (hm : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (hx' : x < M) (hy' : y < M) (hdiv : M ∣ x - y) : x = y := by
  obtain ⟨z, hz⟩ := hdiv
  by_cases hzero : z = 0
  · rw [hzero, mul_zero] at hz
    omega
  · rcases lt_or_gt_of_ne hzero with hn | hp
    · have hle : z ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hm)
      rw [mul_neg_one] at hmul
      omega
    · have hge : 1 ≤ z := by omega
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hm)
      rw [mul_one] at hmul
      omega

end TwoRootSwitchDraft
