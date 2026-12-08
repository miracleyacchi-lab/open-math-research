import Mathlib

namespace ResearchVerification

-- A normalized cross-row identity, independent of tensor-specific geometry.
theorem collision_difference_identity {K A V : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
    (f : A →ₗ[K] V) (x u v : A) (t : K) :
    f (x + t • v) - f (x + t • u) = t • f (v - u) := by
  rw [map_add, map_add, map_smul, map_smul, map_sub, smul_sub]
  abel

-- Nonzero-parameter difference division remains in the actual row span.
theorem collision_difference_mem {K A V : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
    (f : A →ₗ[K] V) (x u v : A) (t : K) (ht : t ≠ 0)
    (P : Submodule K V) (hu : f (x + t • u) ∈ P)
    (hv : f (x + t • v) ∈ P) : f (v - u) ∈ P := by
  have h : t • f (v - u) ∈ P := by
    rw [← collision_difference_identity f x u v t]
    exact P.sub_mem hv hu
  have h' := P.smul_mem t⁻¹ h
  simpa [smul_smul, ht] using h'

#print axioms collision_difference_identity
#print axioms collision_difference_mem

end ResearchVerification
