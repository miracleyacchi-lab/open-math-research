import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.External.Upper47

variable {K U V W Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- The original private equations P force every solution into B's range.
A full-column certificate after parametrization then eliminates every
original solution, not only the ones already expressed in coordinates. -/
theorem original_common_ker_eq_bot
    (P : U →ₗ[K] W) (B : V →ₗ[K] U) (M : U →ₗ[K] Z)
    (hcover : P.ker ≤ B.range) (hred : Function.Injective (M.comp B)) :
    P.ker ⊓ M.ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x ∈ P.ker ∧ x ∈ M.ker at hx
  obtain ⟨v,rfl⟩ := hcover hx.1
  have hz : (M.comp B) v = (M.comp B) 0 := by
    simpa only [map_zero, LinearMap.comp_apply] using LinearMap.mem_ker.mp hx.2
  have hv : v=0 := hred hz
  simp [hv]

/-- Rank accounting can supply the cover when a candidate kernel basis is
already known to land in the private kernel. -/
theorem original_common_ker_eq_bot_of_finranks
    (P : U →ₗ[K] W) (B : V →ₗ[K] U) (M : U →ₗ[K] Z)
    [FiniteDimensional K P.ker]
    (hland : B.range ≤ P.ker)
    (hsize : Module.finrank K P.ker ≤ Module.finrank K B.range)
    (hred : Function.Injective (M.comp B)) :
    P.ker ⊓ M.ker = ⊥ := by
  have e : B.range = P.ker := Submodule.eq_of_le_of_finrank_le hland hsize
  exact original_common_ker_eq_bot P B M e.symm.le hred

#print axioms original_common_ker_eq_bot
#print axioms original_common_ker_eq_bot_of_finranks
end RectangularH3.External.Upper47
