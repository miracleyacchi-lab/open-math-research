import FourierAugmented129
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Basic exact column operations for the conic witness. No assumption
that an abstract quotient is the quotient of unspecified marks. -/
namespace RectangularH3.Fourier129
open scoped BigOperators

section
variable {I J V W : Type*}
variable [Fintype I] [Fintype J]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Lift verified quotient independence back across the actual independent
baseline radial columns. -/
theorem lift_independence_of_zero_block (π : V →ₗ[ℂ] W)
    (u : I → V) (v : J → V) (hu : LinearIndependent ℂ u)
    (hzero : ∀ i, π (u i) = 0)
    (hv : LinearIndependent ℂ (fun j => π (v j))) :
    LinearIndependent ℂ (Sum.elim u v) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hrel
  rw [Fintype.sum_sum_type] at hrel
  have hsum : ∑ j, f (.inr j) • π (v j) = 0 := by
    simpa only [map_add, map_sum, map_smul, Sum.elim_inl, Sum.elim_inr,
      hzero, smul_zero, Finset.sum_const_zero, zero_add, map_zero] using congrArg π hrel
  have hright := Fintype.linearIndependent_iff.mp hv _ hsum
  have hleft : ∑ i, f (.inl i) • u i = 0 := by
    simpa only [hright, zero_smul, Finset.sum_const_zero, add_zero,
      Sum.elim_inl, Sum.elim_inr] using hrel
  intro t
  cases t with
  | inl i => exact Fintype.linearIndependent_iff.mp hu _ hleft i
  | inr j => exact hright j

omit [Fintype I] [Fintype J] in
/-- Dropping the virtual columns and/or surplus columns preserves the
literal independent list, with the retained labels explicitly embedded. -/
theorem retain_two_lists {I' J' : Type*} (p : I' ↪ I) (q : J' ↪ J)
    (u : I → V) (v : J → V) (h : LinearIndependent ℂ (Sum.elim u v)) :
    LinearIndependent ℂ (Sum.elim (u ∘ p) (v ∘ q)) := by
  let em : I' ⊕ J' ↪ I ⊕ J := p.sumMap q
  simpa [em, Function.comp_def, Sum.elim_map] using h.comp em em.injective
end

#print axioms lift_independence_of_zero_block
#print axioms retain_two_lists
end RectangularH3.Fourier129
