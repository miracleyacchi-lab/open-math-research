import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Normalize the first h−1 marked planes by one quotient change of
coordinates. The new residual factor is their actual complement,
not a separately chosen chart in the ambient quotient. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

universe u
variable {K X W : Type u} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup W] [Module K W]

theorem higherQuotientCoordinates218 (A : X →ₗ[K] W) (ha : Function.Injective A) :
    ∃ (D : Submodule K W) (E : W ≃ₗ[K] (X × D)), ∀ x, E (A x) = (x,0) := by
  let U := LinearMap.range A
  let e := LinearEquiv.ofInjective A ha
  obtain ⟨D,hD⟩ := Submodule.exists_isCompl U
  let g := U.prodEquivOfIsCompl D hD
  refine ⟨D,g.symm.trans (LinearEquiv.prodCongr e.symm (LinearEquiv.refl K D)),fun x => ?_⟩
  have he : A x = ((e x : U) : W) := rfl
  change (LinearEquiv.prodCongr e.symm (LinearEquiv.refl K D)) (g.symm (A x)) = _
  rw [he,Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact Prod.ext (e.symm_apply_apply x) rfl

theorem higherQuotientDimension218 [FiniteDimensional K X] [FiniteDimensional K W]
    (D : Submodule K W) (E : W ≃ₗ[K] (X × D)) :
    finrank K D + finrank K X = finrank K W := by
  have hd := E.finrank_eq
  rw [Module.finrank_prod] at hd
  omega

#print axioms higherQuotientCoordinates218
end RectangularH3.FortyEight.SmallWide
