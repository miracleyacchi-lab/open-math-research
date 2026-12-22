import Plateau

namespace RectangularH3
open scoped Nat

/-- A true ceiling equality with literal slack; no real-valued approximation
or strict/non-strict endpoint exchange is involved. -/
private theorem ceil_eq_iff_literal_slack0812 {N D R S : ℕ}
    (hD : 0<D) (hR : 0<R) (h : N+S=D*R) :
    N ⌈/⌉ D=R ↔ S<D := by
  have hprev : D*(R-1)+D=D*R := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  rw [ceil_eq_iff hD hR]
  omega

/-- Whole two-parameter family, including unbounded gap: the first owner's
rank is literally a multiple of a. The width threshold is exact. -/
theorem expected_owner_divisor_even0812 {d m t : ℕ} (hm : 0<m) :
    expected (d+2) (2*m) (2*m+4*t+d)=(d+2)*(m+t) ↔
      (d+2)*(t*(4*t+2*d))<4*m+4*t+2*d := by
  unfold expected
  rw [show d+2+2*m+(2*m+4*t+d)-2=4*m+4*t+2*d by omega]
  apply ceil_eq_iff_literal_slack0812 (by omega)
    (Nat.mul_pos (by omega) (by omega))
  ring

/-- Odd middle width, with t=k+1. The polynomial on the right is written
without natural subtraction, including the exact k=0 boundary. -/
theorem expected_owner_divisor_odd0812 {d m k : ℕ} :
    expected (d+3) (2*m+1) (2*m+4*k+d+4)=(d+3)*(m+k+1) ↔
      (d+3)*(4*k*k+6*k+2+2*d*k+d)<4*m+4*k+2*d+6 := by
  unfold expected
  rw [show d+3+(2*m+1)+(2*m+4*k+d+4)-2=4*m+4*k+2*d+6 by omega]
  apply ceil_eq_iff_literal_slack0812 (by omega)
    (Nat.mul_pos (by omega) (by omega))
  ring

#print axioms expected_owner_divisor_even0812
#print axioms expected_owner_divisor_odd0812
end RectangularH3
