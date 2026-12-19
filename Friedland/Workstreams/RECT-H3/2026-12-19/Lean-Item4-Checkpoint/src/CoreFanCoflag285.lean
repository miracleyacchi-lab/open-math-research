import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! The contact annihilator is the actual restriction to the pair
tangent of the coflag, not an independent plane. Its two dimension
identities follow from the one quotient map and its dual. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section
variable {K A V : Type*} [Field K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def fanContactRestriction285 (S : Submodule K V) (F : A →ₗ[K] V) :
    S.dualAnnihilator →ₗ[K] Module.Dual K A :=
  (S.mkQ.comp F).dualMap.comp S.dualQuotEquivDualAnnihilator.symm.toLinearMap

omit [FiniteDimensional K A] [FiniteDimensional K V] in
theorem fan_contact_restrict_apply285 (S : Submodule K V) (F : A →ₗ[K] V)
    (z : S.dualAnnihilator) (u : A) :
    fanContactRestriction285 S F z u = z.val (F u) := by
  exact Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk S z (F u)

theorem fan_contact_coflag_dimensions285 (S : Submodule K V) (F : A →ₗ[K] V) :
    let w := finrank K (LinearMap.range (S.mkQ.comp F))
    w+finrank K (LinearMap.ker (S.mkQ.comp F))=finrank K A ∧
      finrank K (LinearMap.ker (fanContactRestriction285 S F))+w+finrank K S=finrank K V := by
  dsimp only
  refine ⟨(S.mkQ.comp F).finrank_range_add_finrank_ker,?_⟩
  have hr : finrank K (LinearMap.range (fanContactRestriction285 S F)) =
      finrank K (LinearMap.range (S.mkQ.comp F)) := by
    rw [fanContactRestriction285,LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hk := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := S.dualAnnihilator) (V₂ := Module.Dual K A) (fanContactRestriction285 S F)
  rw [hr] at hk
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  omega

#print axioms fan_contact_coflag_dimensions285
end
end RectangularH3.FortyEight.SmallWide
