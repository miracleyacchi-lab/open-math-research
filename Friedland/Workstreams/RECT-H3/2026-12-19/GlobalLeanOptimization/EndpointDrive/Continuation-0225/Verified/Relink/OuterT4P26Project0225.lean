import LowerOddBoundaryCutP250225
import OuterT4PureHit0225
import T4EvenScope0143

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat

theorem outer_t4_p26_empty0225 {a b c : Nat}
    (hs : Strict a b c) (ha:25≤a) (ha':a≤47) (hb:400*a≤b)
    (hc:c=L a b+4) : ¬scopeAfterLowerOddBoundary0225 a b c := by
  intro hp
  by_cases he : b%2=0 ∨ a%2=0
  · have hc' : c=a+b+2 := by unfold L at hc; have := hs.ordered₁; omega
    have hp24 : scopeAfterEvenSmallShort0058 a b c := hp.1.1
    rw [hc'] at hs hp24
    have hb0 := early_four_even_p24_bound0143 hs (by omega) he hp24
    have hprod : a*a≤399*a := Nat.mul_le_mul_right a (by omega)
    omega
  · have hoa : a%2=1 := by omega
    have hob : b%2=1 := by omega
    have hP3 : scopeAfterPureNumericRoster1858 a b c := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact hP3.2.2 (outer_odd_t4_pure_hit0225 ha ha' hb hc hoa hob)

#print axioms outer_t4_p26_empty0225
end RectangularH3.Backwards107
