import OuterShiftBudget2033
import ThirdFourFiniteDelivery102
namespace RectangularH3.EarlyTransport46

theorem seven_five_numeric_delivery0338 {m U V D Z : ℕ}
    (hm : 41≤m) (hu : U≤2) (hv : V≤2) (hcharge : 5≤D+U+V) :
    (((2*m-(m+U))*(2*m+10-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+9)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+Z):ℕ):ℤ) := by
  simp only [Nat.cast_mul,Nat.cast_sub (show m+U≤2*m by omega),
    Nat.cast_sub (show (m+U)+(m+V)≤2*m+10 by omega),
    Nat.cast_sub (show m+V≤7*m+9-(m+U) by omega),
    Nat.cast_sub (show m+U≤7*m+9 by omega)]
  push_cast
  have hcast : 5-(U:ℤ)-V≤(D:ℤ) := by omega
  have hp := mul_le_mul_of_nonneg_left hcast (show (0:ℤ)≤m by positivity)
  have hterm : (0:ℤ)≤(U:ℤ)*(10-U-V) := mul_nonneg (by positivity) (by omega)
  have hhUV : (U:ℤ)+V≤9 := by omega
  have hmon : (0:ℤ)≤(D:ℤ)*(Z:ℤ) := mul_nonneg (by positivity) (by positivity)
  nlinarith only [hp,hterm,hhUV,hmon]
#print axioms seven_five_numeric_delivery0338
end RectangularH3.EarlyTransport46
