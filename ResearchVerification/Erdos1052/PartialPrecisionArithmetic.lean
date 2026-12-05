import Mathlib

namespace ResearchVerification.Erdos1052.PartialPrecision

/-- A complementary source factor preserves nondivisibility of integral carries. -/
theorem carry_not_dvd (ell d M A q prev cur : ℤ)
    (hd : ell ∣ d) (hp : ¬ ell ∣ q^2 * prev)
    (he : M * cur = d * A + q^2 * prev) : ¬ ell ∣ cur := by
  intro hc
  have h1 : ell ∣ M * cur := dvd_mul_of_dvd_right hc M
  have h2 : ell ∣ d * A := dvd_mul_of_dvd_left hd A
  rw [he] at h1
  have h3 : ell ∣ d * A + q^2 * prev - d * A := dvd_sub h1 h2
  have hcancel : d * A + q^2 * prev - d * A = q^2 * prev := by ring
  rw [hcancel] at h3
  exact hp h3

/-- The small complementary-source alternative scales by its actual factor. -/
theorem small_source (d M V Q : ℤ) (hd : 0 < d)
    (hM : M < 2 * V) (hQ : Q = d * M) : Q < 2 * d * V := by
  rw [hQ]
  calc
    d * M < d * (2 * V) := mul_lt_mul_of_pos_left hM hd
    _ = 2 * d * V := by ring

end ResearchVerification.Erdos1052.PartialPrecision

#print axioms ResearchVerification.Erdos1052.PartialPrecision.carry_not_dvd
#print axioms ResearchVerification.Erdos1052.PartialPrecision.small_source
