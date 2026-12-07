import Mathlib

namespace ResearchVerification.Friedland

/-- A primary equation can be lifted through the eliminated block exactly when
    its right-hand side lies in the range of that block. -/
theorem multi_primary_elimination_iff
    {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (L : U →ₗ[K] W) (P : V →ₗ[K] W) (v : V) :
    (∃ u : U, L u + P v = 0) ↔ P v ∈ LinearMap.range L := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨-u, ?_⟩
    rw [map_neg]
    calc
      -(L u) = -(L u) + (L u + P v) := by rw [h, add_zero]
      _ = P v := by abel
  · rintro ⟨u, hu⟩
    refine ⟨-u, ?_⟩
    rw [map_neg, hu, neg_add_cancel]

/-- When the eliminated block is injective, its lift is unique. -/
theorem multi_primary_elimination_unique
    {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (L : U →ₗ[K] W) (P : V →ₗ[K] W)
    (hL : Function.Injective L) (v : V) :
    (∃! u : U, L u + P v = 0) ↔ P v ∈ LinearMap.range L := by
  constructor
  · rintro ⟨u, hu, _⟩
    exact (multi_primary_elimination_iff L P v).mp ⟨u, hu⟩
  · intro hv
    obtain ⟨u, hu⟩ := (multi_primary_elimination_iff L P v).mpr hv
    refine ⟨u, hu, ?_⟩
    intro u' hu'
    apply hL
    exact add_right_cancel (hu'.trans hu.symm)

/-- Kernel and cokernel dimensions have the correct signed difference. -/
theorem multi_primary_signed_excess (m a : ℤ) :
    max 0 (a - (m - 1)) - max 0 (m - 1 - a) = a - (m - 1) := by
  by_cases h : a ≤ m - 1
  · rw [max_eq_left (by omega : a - (m - 1) ≤ 0),
        max_eq_right (by omega : 0 ≤ m - 1 - a)]
    omega
  · rw [max_eq_right (by omega : 0 ≤ a - (m - 1)),
        max_eq_left (by omega : m - 1 - a ≤ 0)]
    omega

end ResearchVerification.Friedland
