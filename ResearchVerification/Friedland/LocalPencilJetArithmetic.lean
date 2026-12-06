import Mathlib

namespace ResearchVerification.Friedland

/-- The cubic test is unchanged when the second-order lift is shifted by
    a multiple of the initial tangent direction. -/
theorem localPencilJet_reparamInvariant {R : Type*} [CommRing R]
    (a b c d k : R) :
    a * (d + 2 * k * b) - b * (c + 2 * k * a) = a * d - b * c := by
  ring

/-- Cross multiplication detects the first nonconstant coefficient of the
    two rescaled quadratic series. -/
theorem localPencilJet_crossExpansion {R : Type*} [CommRing R]
    (a b c d s : R) :
    a * (b + s * d) - b * (a + s * c) = s * (a * d - b * c) := by
  ring

end ResearchVerification.Friedland
