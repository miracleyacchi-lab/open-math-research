import FirstGapTransportBudget
import Mathlib.Tactic.Linarith

namespace Friedland.RectH3.FirstGap

/-- Linear parts of (6) for the even wide regime of the first-gap transport. -/
theorem wide_even_margins {a m h : ℤ} (ha : 116 ≤ a) (hm : 3*a ≤ m)
    (hlo : 3*a ≤ 14*h) (hhi : 4*h ≤ a) :
    2*h ≤ a-2*h ∧ a-2*h ≤ 3*(2*h) ∧
    12 ≤ m-a-h-1 ∧ 6 ≤ m-2*a-3*h+2 ∧
    24 ≤ m-2*a-3*h+2 ∧
    h+1 ≤ a-1 ∧ (a+h-3+1)/2+2 ≤ a-1 := by omega

/-- Linear parts of (6) for the odd wide regime of the first-gap transport. -/
theorem wide_odd_margins {a m h : ℤ} (ha : 116 ≤ a) (hm : 3*a ≤ m)
    (hlo : 5*a ≤ 7*h) (hhi : 4*h ≤ 3*a) :
    1 ≤ a-h ∧ a-h ≤ 2*h-a ∧
    2*h-a ≤ 2*(a-h) ∧ 2*(a-h) ≤ 3*(2*h-a) ∧
    12 ≤ m+1-h ∧ 24 ≤ m+(a-h)-2*h+2 ∧
    24 ≤ m-h+1-(2*h-2) ∧ h ≤ a-1 := by omega

theorem wide_even_avoidance {a h : ℤ} (ha : 116 ≤ a)
    (hlo : 3*a ≤ 14*h) (hhi : 4*h ≤ a) :
    2*h + (a-2*h) + (a-2*h) - 1 < h * (a-2*h-2) := by
  have hbig : 24 ≤ h := by omega
  have h1 := mul_nonneg (show 0 ≤ h-24 by omega) (show 0 ≤ a-2*h-2 by omega)
  nlinarith

theorem wide_odd_avoidance {a h : ℤ} (ha : 116 ≤ a)
    (hlo : 5*a ≤ 7*h) (hhi : 4*h ≤ 3*a) :
    (2*h-a) + 2*(a-h) + (a-h) - 1 < (2*h-a) * ((a-h)-1) := by
  have h1 := mul_nonneg (show 0 ≤ 2*h-a-49 by omega) (show 0 ≤ a-h-1 by omega)
  nlinarith

end Friedland.RectH3.FirstGap

namespace Friedland.RectH3.FirstGap

theorem slack_nonneg_of_ceiling (a b : ℤ) (hd : 0 < 2*(a+b-2)+1) :
    0 ≤ slack a b ((a*b*(a+b-1) + (2*(a+b-2)+1) - 1) / (2*(a+b-2)+1)) := by
  let d := 2*(a+b-2)+1
  let N := a*b*(a+b-1)
  have h : (N+d-1) % d < d := Int.emod_lt_of_pos (N+d-1) hd
  have he := Int.emod_add_mul_ediv (N+d-1) d
  change 0 ≤ slack a b ((N+d-1)/d)
  have hlin : N ≤ d * ((N+d-1)/d) := by omega
  have id (q : ℤ) : slack a b q = d*q-N := by
    dsimp [d,N,slack]
    ring
  rw [id]
  exact sub_nonneg.mpr hlin

end Friedland.RectH3.FirstGap
