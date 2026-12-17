import ThirdCanonicalThin105
import ThirdCanonicalTwo105
import ThirdCanonicalThree105

namespace RectangularH3.EarlyTransport46

/-- All nonnegative canonical third-gap layers through t=3, with no assumed
geometry, no truncated search, and the genuine original integer-grid witness. -/
theorem third_gap_canonical_le_three_grid105 {a b t : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : t<a) (ht3 : t≤3)
    (hlo : t*(a+b-2-t+1)≤a*b-expected a b (a+b+1))
    (hE : a*b-expected a b (a+b+1)≤t*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hs : (a+b+1)*t≤expected a b (a+b+1)
  · exact third_gap_actual_canonical_nonnegative104 ha hab ht hlo hs hE
  have hthin := third_canonical_thin_bounds105 ha hab ht hlo (by omega)
  have ht' : t=2 ∨ t=3 := by have h := hthin.2.1; omega
  rcases ht' with rfl|rfl
  · exact third_gap_canonical_two_grid105 ha hab hlo hE
  · exact third_gap_canonical_three_grid105 ha hab hlo hE

#print axioms third_gap_canonical_le_three_grid105
end RectangularH3.EarlyTransport46
