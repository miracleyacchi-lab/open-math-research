import Mathlib

namespace ResearchVerification

/-- Arithmetic identities for the row-collision transport family. Draft, not compiled. -/
theorem rowTransportPerfect (j : ℤ) :
    (4*j^2*(4*j+3)) * ((4*j+3)+2*(2*j*(4*j+1))-2) =
      (4*j+3)*(2*j*(4*j+1))^2 := by
  ring

theorem rowTransportLowBudget (j : ℤ) :
    (4*j^2-2*j)+2*j*(2*j+(2*j+2)) = 12*j^2+2*j := by
  ring

theorem rowTransportHighBudget (j : ℤ) :
    (4*j^2+2*j)-(2*j+2) = (4*j^2-1)-1 := by
  ring

theorem rowTransportColumnBudget (j : ℤ) (hj : 2 ≤ j) :
    4*j^2+8*j ≤ 2*j*(4*j+1)-2*j := by
  nlinarith [mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ j-2 by omega)]

end ResearchVerification
