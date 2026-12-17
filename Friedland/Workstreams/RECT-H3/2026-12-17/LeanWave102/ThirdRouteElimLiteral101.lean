import ThirdRouteComplete101
import ThirdGapCheckedGates101

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Apply the checked arithmetic dispatch at the literal original ceiling
ranks. Every unproved geometric or finite-part terminal remains an argument. -/
theorem third_route_elim_literal101 {a b : Nat} {Goal : Prop} (ha : 4≤a) (hab : a≤b)
    (small : a≤8 → Goal)
    (four : 17≤b → thirdLiteralExpected101 a b (a+b+1)=(a*(2*b+3)) ⌈/⌉ 4 → Goal)
    (canonical : ∀ s, s<a →
      s*(a+b-2-s+1)≤a*b-thirdLiteralExpected101 a b (a+b+1) →
      a*b-thirdLiteralExpected101 a b (a+b+1)<(s+1)*(a+b-2-s) →
      a*b-thirdLiteralExpected101 a b (a+b+1)≤s*(a+b-2) → Goal)
    (analytic : 25≤a → 6*a≤b → 696≤b →
      thirdLiteralExpected101 a b (a+b+1)≠(a*(2*b+3)) ⌈/⌉ 4 → Goal)
    (finite : ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
      (25≤a ∧ a<116 ∧ b<696)) → Goal) :
    Goal := by
  cases third_route_complete101 ha hab with
  | small h => exact small h
  | four hw he => exact four hw he
  | canonical s hs h₁ h₂ h₃ => exact canonical s hs h₁ h₂ h₃
  | analytic ha hba hb he => exact analytic ha hba hb he
  | finite hh => exact finite hh

#print axioms third_route_elim_literal101
end RectangularH3.EarlyTransport46
