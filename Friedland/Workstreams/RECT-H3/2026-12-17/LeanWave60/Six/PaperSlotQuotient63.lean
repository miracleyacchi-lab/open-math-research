import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.Paper
section
variable {U W V : Type*} [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [Module ℂ W] [Module ℂ U] [Module ℂ V]
def relativeRight (B A : (U × W) ≃ₗ[ℂ] V) : W →ₗ[ℂ] W :=
  (LinearMap.snd ℂ U W).comp
    (B.symm.toLinearMap.comp (A.toLinearMap.comp (LinearMap.inr ℂ U W)))
theorem relativeRight_bijective [FiniteDimensional ℂ W]
    (B A : (U × W) ≃ₗ[ℂ] V) (hSame : ∀ u, B (u,0)=A (u,0)) :
    Function.Bijective (relativeRight B A) := by
  have hI : Function.Injective (relativeRight B A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    change (B.symm (A (0,w))).2=0 at hw
    let u := (B.symm (A (0,w))).1
    have hpair : B.symm (A (0,w))=(u,0) := Prod.ext rfl hw
    have he : A (0,w)=A (u,0) := calc
      _=B (B.symm (A (0,w))) := (B.apply_symm_apply _).symm
      _=B (u,0) := congrArg B hpair
      _=A (u,0) := hSame u
    exact congrArg Prod.snd (A.injective he)
  exact ⟨hI,LinearMap.injective_iff_surjective.mp hI⟩
noncomputable def relativeRightEquiv [FiniteDimensional ℂ W]
    (B A : (U × W) ≃ₗ[ℂ] V) (hSame : ∀ u,B (u,0)=A (u,0)) : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective _ (relativeRight_bijective B A hSame)

end
#print axioms relativeRight_bijective
#print axioms relativeRightEquiv
end RectangularH3.Paper
