import FiveCoreSpareCoreMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Projective

namespace RectangularH3.FiveCorePoles.Cotangent

open scoped BigOperators

variable {I U V W Z : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

/-- One change of source coordinates, fixing the entire scalar-cell space. -/
def jointCellShear (A : U →ₗ[ℂ] V) : (U × V) ≃ₗ[ℂ] U × V where
  toFun p := (p.1, p.2 - A p.1)
  invFun p := (p.1, p.2 + A p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp; abel
  map_smul' z p := by simp [smul_sub]

/-- WIDTHFREE_SECOND §2. Each private row can subtract ONLY its own scalar
directions. The single resulting automorphism fixes every scalar cell (thus
all marks and crossed cells), and preserves each selected domain in both
directions. It kills the scalar target component on the actual private cells. -/
theorem joint_cell_normalization
    (ι : I → U →ₗ[ℂ] U) (π : I → U →ₗ[ℂ] U)
    (S : I → Submodule ℂ V)
    (ψ : V →ₗ[ℂ] Z) (D : U →ₗ[ℂ] Z)
    (diagonal : ∀ i j u, π i (ι j u) = if i = j then u else 0)
    (complete : ∀ u, ∑ i, ι i (π i u) = u)
    (localOnto : ∀ i, Function.Surjective (ψ.comp (S i).subtype)) :
    ∃ T : (U × V) ≃ₗ[ℂ] U × V,
      (∀ v, T (0,v) = (0,v)) ∧
      (∀ i u v, v ∈ S i → (T (ι i u,v)).2 ∈ S i ∧
                        (T.symm (ι i u,v)).2 ∈ S i) ∧
      (∀ u, D (T (u,0)).1 + ψ (T (u,0)).2 = 0) := by
  classical
  have hLift (i : I) : ∃ σ : Z →ₗ[ℂ] S i,
      (ψ.comp (S i).subtype).comp σ = LinearMap.id :=
    (ψ.comp (S i).subtype).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (localOnto i))
  choose σ hσ using hLift
  let B (i : I) : U →ₗ[ℂ] S i := (σ i).comp (D.comp (ι i))
  let A : U →ₗ[ℂ] V := ∑ i, ((S i).subtype.comp (B i)).comp (π i)
  have hA (u : U) : A u = ∑ i, (B i (π i u) : V) := by
    simp [A,LinearMap.sum_apply]
  have hlocal (i : I) (u : U) : A (ι i u) = B i u := by
    rw [hA,Finset.sum_eq_single i]
    · simp [diagonal]
    · intro j _ hj
      simp [diagonal,hj]
    · simp
  have hψ (i : I) (u : U) : ψ (B i u : V) = D (ι i u) :=
    congrArg (fun f : Z →ₗ[ℂ] Z => f (D (ι i u))) (hσ i)
  refine ⟨jointCellShear A,?_,?_,?_⟩
  · intro v
    simp [jointCellShear]
  · intro i u v hv
    change v - A (ι i u) ∈ S i ∧ v + A (ι i u) ∈ S i
    rw [hlocal]
    exact ⟨(S i).sub_mem hv (B i u).property,(S i).add_mem hv (B i u).property⟩
  · intro u
    change D u + ψ (0 - A u) = 0
    have hh : ψ (A u) = D u := by
      rw [hA,map_sum]
      simp only [hψ,← map_sum D,complete]
    simp [hh]

#print axioms joint_cell_normalization
end RectangularH3.FiveCorePoles.Cotangent
