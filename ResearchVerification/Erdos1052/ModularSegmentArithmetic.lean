import Mathlib

namespace ResearchVerification

/-- An arithmetic consequence of the modular return bound. The return itself
    and the actual forest decomposition are proved on paper, not here. -/
theorem modular_segment_vertex_cap (p d r v : ℕ)
    (hd : 1 ≤ d) (hr : r < p) (hv : v ≤ 1 + d * r) : v ≤ d * p := by
  have h : d * (r + 1) ≤ d * p := Nat.mul_le_mul_left d (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- If each of J segments has at most d*B vertices, a band with more
    vertices cannot be covered by them. -/
theorem modular_segment_band_overflow (J d B V : ℕ)
    (h : J * d * B + 1 ≤ V) : ¬ V ≤ J * d * B := by
  omega

/-- Nonzero integer cross-product gap, expressed without division. -/
theorem modular_segment_cross_gap (u v : ℤ) (h : u ≠ v) : 1 ≤ |u - v| := by
  by_cases hle : v ≤ u
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr (by omega : u ≤ v))]
    omega

#print axioms modular_segment_vertex_cap
#print axioms modular_segment_band_overflow
#print axioms modular_segment_cross_gap

end ResearchVerification
