import Mathlib.Tactic.Ring

namespace Friedland.RectH3.FirstGap

/-- Signed slack, with all expressions written in integers before subtraction. -/
def slack (a b R : ℤ) : ℤ := R * (a + b - 2) - (a + b - 1) * (a * b - R)

/-- Two even A-stars and one B-star per paired owner: left over supply minus
left over demand, after paying for each star size and counting its crossed rows. -/
theorem even_transport_balance (a m h : ℤ) :
    h * ((m - (a + h - 3 + 4)) + (m + 1 - (h + 1))) -
      ((a - 2*h) * (m-h) -
       h * ((2*(a+h-3)+4) + (2*(h+1)-2))) =
      slack a (2*m) (a*m+h) := by
  unfold slack
  ring

/-- Odd transport: there are k low targets and k high targets; each sender
uses one filled star.  No assertion of packet placement is used in this identity. -/
theorem odd_transport_balance (a m k : ℤ) :
    (a - 2*k) * (m + 1 - (a-k)) -
      (k * ((m+k) + (m-(a-k)+1)) -
        (a - 2*k) * (2*(a-k)-2)) =
      slack a (2*m+1) (a*m+a-k) := by
  unfold slack
  ring

/-- The odd low-receiver activation cap is the total supplied derivative count
minus the crossed bonus of its compulsory filled star. -/
theorem odd_low_activation (m k h activated : ℤ)
    (hD : 1 ≤ h-k) (hbudget : activated + (h-2) = m+k) :
    activated ≤ m+1 := by omega

/-- At odd sender excess one, the stated derivative-count argument leaves
exactly the receiver cap. -/
theorem odd_low_excess_one (m k h activated : ℤ)
    (hD : h-k = 1) (hbudget : activated + (h-2) = m+k) :
    activated = m+1 := by omega

end Friedland.RectH3.FirstGap
