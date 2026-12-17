import ThirdCanonicalMatching104
import ThirdOwnerArithmetic105

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact owner-shortage test on the literal critical rank of the third gap. -/
theorem third_slot_shortage_iff105 {a b t : Nat} (ha : 4≤a) (hab : a≤b) :
    expected a b (a+b+1)<(a+b+1)*t ↔ a*b+2≤t*(2*a+2*b-1) :=
  third_literal_slots_iff105 ha hab

/-- The unresolved branch with fewer than ct slots is thin in a and b for
every fixed layer t. This is arithmetic, not yet a GridSpan theorem. -/
theorem third_canonical_thin_bounds105 {a b t : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : t<a) (hlo : t*(a+b-2-t+1)≤a*b-expected a b (a+b+1))
    (hs : expected a b (a+b+1)<(a+b+1)*t) :
    2*t+1≤a ∧ a+1≤4*t ∧ (a-2*t)*b+2≤t*(2*a-1) ∧ b+2≤4*t*t+t :=
  third_thin_of_product105 hab
    (third_canonical_twice_lt104 ha hab ht hlo) ((third_slot_shortage_iff105 ha hab).mp hs)

#print axioms third_slot_shortage_iff105
#print axioms third_canonical_thin_bounds105
end RectangularH3.EarlyTransport46
