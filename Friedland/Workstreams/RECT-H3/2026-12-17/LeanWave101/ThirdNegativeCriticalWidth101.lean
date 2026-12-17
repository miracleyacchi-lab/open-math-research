import ThirdCriticalDeficit101
import ThirdNegativeWidthArithmetic101

namespace RectangularH3.EarlyTransport46

/-- Third-gap negative canonical bands above the a=116 breakpoint are
automatically wide enough for the exact checked analytic construction. -/
theorem third_negative_critical_width101 {a b s : Nat} (ha : 116≤a) (hab : a≤b)
    (hneg : s*(a+b-2)<a*b-thirdCritical101 a b)
    (hband : a*b-thirdCritical101 a b<(s+1)*(a+b-2-s)) :
    6*a≤b ∧ 696≤b :=
  third_negative_width_arithmetic101 ha (third_quarter_deficit101 ha hab) hneg hband

#print axioms third_negative_critical_width101
end RectangularH3.EarlyTransport46
