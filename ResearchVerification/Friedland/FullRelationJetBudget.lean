import Mathlib

namespace ResearchVerification

-- A whole relation in the constant matrix, not just a duplicate row.
theorem fullRelation_jet_mem {K E V : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    (f g : E →ₗ[K] V) (v : E) (t : K) (ht : t ≠ 0)
    (P : Submodule K V) (hv : f v = 0)
    (h : f v + t • g v ∈ P) : g v ∈ P := by
  rw [hv, zero_add] at h
  have h' := P.smul_mem t⁻¹ h
  simpa [smul_smul, ht] using h'

-- Exact dual certificate for the actual sparse 5 x 6 x 6 pencil.
theorem sparseJetValuationBudget (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : ℤ)
    (hn2 : 0 ≤ m2) (hn6 : 0 ≤ m6)
    (h0 : m3 - m2 ≤ 8) (h1 : m5 - m9 ≤ 8)
    (h2 : m1 + m4 + m10 - m8 - m11 ≤ 4)
    (h3 : -m1 + m2 - m3 - m5 - m10 ≤ -26)
    (h4 : -m1 - m3 - m5 + m7 - m10 ≤ -26)
    (h5 : -m4 - m7 ≤ -2) (h6 : m0 - m4 - m7 = 4) :
    42 ≤ m0+m1+m2+m3+m4+m5+m6+m7+m8+m9+m10+m11 := by
  linarith only [hn2, hn6, h0, h1, h2, h3, h4, h5, h6]

#print axioms fullRelation_jet_mem
#print axioms sparseJetValuationBudget

end ResearchVerification
