import Mathlib

namespace ResearchVerification

/-- Positive cofactor below the minimum dyadic multiplier, even-star case. -/
theorem erdos1052_star_even_cofactor (D C u t : ℤ)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (hDC : D*C < u)
    (hcong : D*(2*C-1) = 1+2*u*t) : D = 1 ∧ C = 1 := by
  have hDle : D ≤ D*C := by
    calc
      D = D*1 := by ring
      _ ≤ D*C := mul_le_mul_of_nonneg_left hC (by omega)
  have hu : 0 < u := by omega
  have hlo : 1 ≤ D*(2*C-1) := by nlinarith only [hD,hDle]
  have hhi : D*(2*C-1) < 2*u := by nlinarith only [hD,hDC]
  have ht : t = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hneg := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ 2*u by omega)
      linarith only [hcong,hlo,hneg,hu]
    · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ 2*u by omega)
      linarith only [hcong,hhi,hpos]
  have hval : D*(2*C-1)=1 := by simpa [ht] using hcong
  have hd1 : D=1 := by nlinarith only [hD,hDle,hval]
  subst D
  constructor
  · rfl
  · linarith only [hval]

/-- Positive cofactor and signed congruence, odd-star case. -/
theorem erdos1052_star_odd_cofactor (D C u t : ℤ)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (hDC : D*C < u)
    (hcong : D*(2*C+1)+1 = 2*u*t) : 2*u = 2*D*C+D+1 := by
  have hDle : D ≤ D*C := by
    calc
      D = D*1 := by ring
      _ ≤ D*C := mul_le_mul_of_nonneg_left hC (by omega)
  have hu : 0 < u := by omega
  have hlo : 0 < D*(2*C+1)+1 := by nlinarith only [hD,hDle]
  have hhi : D*(2*C+1)+1 < 4*u := by nlinarith only [hD,hDle,hDC]
  have ht : t = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*u by omega) (show t ≤ 0 by omega)
      linarith only [hcong,hlo,hneg]
    · have hpos := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) (show 0 ≤ 2*u by omega)
      linarith only [hcong,hhi,hpos]
  rw [ht] at hcong
  linear_combination -hcong

/-- Exact first residual, before using the valuation of a Mersenne product. -/
theorem erdos1052_star_first_residual (D C A u B : ℤ)
    (h : D*C*A=B+1) (hu : 2*u=2*D*C+D+1) :
    2*D*C*(u*A-1)=2*u*B+D+1 := by
  calc
    2*D*C*(u*A-1) = 2*u*(D*C*A)-2*D*C := by ring
    _ = 2*u*(B+1)-2*D*C := by rw [h]
    _ = 2*u*B+D+1 := by linear_combination hu

/-- Exact second residual; the parity conclusion also needs genuine primality
    and the common plus-power source gcd, not assumed in this helper. -/
theorem erdos1052_star_second_residual (D v : ℤ) :
    (2*v+D+1)*(v-1)+D+1=v*(2*v+D-1) := by ring

#print axioms erdos1052_star_even_cofactor
#print axioms erdos1052_star_odd_cofactor
#print axioms erdos1052_star_first_residual
#print axioms erdos1052_star_second_residual

end ResearchVerification
