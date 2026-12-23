import Five812CutP380853
import P37EarlyAncestorFacts0853
import OuterPositiveThroughFourP260225

namespace RectangularH3.Backwards107

/-- All positive t≤4 in the older OUTER branch are already absent from
the actual latest P37. This is the old cut, not a new region theorem. -/
theorem p39_outer_early_nonpositive0933 {a b c : ℕ}
    (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (he : c≤L a b+4) (hp : scopeAfterFive8120853 a b c) : c≤L a b := by
  by_contra! hc
  exact outer_positive_through_four_p26_0225 hs ha ha' hb hc he
    ((p37_early_ancestor_facts0853 hp.1.1).2.2.1)

#print axioms p39_outer_early_nonpositive0933
end RectangularH3.Backwards107
