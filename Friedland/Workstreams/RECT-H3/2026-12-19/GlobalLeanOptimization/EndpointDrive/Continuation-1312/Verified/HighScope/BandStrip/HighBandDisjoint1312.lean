import Case3aScope0848

namespace RectangularH3.Backwards107

/-- The BAND strip criterion E>2b and the prospective high cut are
incompatible. This does not assert that either region has been cut. -/
theorem band_strip_disjoint_high1312 {a b c : ℕ}
    (hBand : 2*b < deficit a b c) :
    ¬ sharedSpineCase3aHighHit0848 a b c := by
  intro h
  have hhigh := h.2.2
  omega

#print axioms band_strip_disjoint_high1312
end RectangularH3.Backwards107
