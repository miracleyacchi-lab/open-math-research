import Mathlib

namespace Erdos1052.PacketLeafArithmetic

/-- The denominator of the normalized odd-power tail exceeds x^2. -/
theorem tail_den_gt_square (x : ℚ) (hx : 4 ≤ x) :
    x^2 < x * (x^2 - 1) := by
  have hxpos : 0 < x := by linarith
  have h : 0 < x^2 - x - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]
  nlinarith [mul_pos hxpos h]

/-- Cross-multiplied upper bound for the normalized positive envelope. -/
theorem envelope_upper_cross (x : ℚ) (hx : 4 ≤ x) :
    (x+1)*(x-1)*(x*(x^2-1)) < x^2*(x*(x^2-1)-1) := by
  have h := tail_den_gt_square x hx
  nlinarith only [h]

/-- Cross-multiplied lower bound for the pure negative abundance. -/
theorem envelope_lower_cross (x : ℚ) (hx : 4 ≤ x) :
    2*(x+1)*(x*(x^2-1)-1) > (2*x+1)*(x*(x^2-1)) := by
  have h1 : 0 < x+1 := by linarith
  have h2 : 0 < x*(x-1)-2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]
  nlinarith only [mul_pos h1 h2]

/-- The Graham tail without the special leaf is strictly smaller. -/
theorem graham_tail_cross (x : ℚ) (hx : 4 ≤ x) :
    6*x^2 < (3*x-1)*(2*x+1) := by
  nlinarith only [hx]

/-- Two pure positive packets cannot occur in a balance with abundance < 2. -/
theorem two_positive_packets (u v : ℚ) (hu : 3/2 < u) (hv : 3/2 < v) :
    2 < u*v := by
  have h : 0 < u - 3/2 := by linarith
  have h' : 0 < v - 3/2 := by linarith
  nlinarith [mul_pos h h']

end Erdos1052.PacketLeafArithmetic
