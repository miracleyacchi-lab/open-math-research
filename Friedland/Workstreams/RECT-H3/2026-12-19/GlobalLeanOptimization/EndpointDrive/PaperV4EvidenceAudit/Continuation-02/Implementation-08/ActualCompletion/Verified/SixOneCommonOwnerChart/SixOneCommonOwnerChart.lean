import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
namespace SixOneCommonOwnerChart
open Function Module

theorem ownerFrame_of_basis {X V L : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V]
    [Fintype L] [DecidableEq L]
    (P : X →ₗ[ℂ] V) (hp : Surjective P) (Y : Basis L ℂ (LinearMap.ker P)) :
    ∃ E : (V × (L → ℂ)) ≃ₗ[ℂ] X, (∀ v c, P (E (v,c)) = v) ∧
      ∀ l, E (0,Pi.single l 1) = (Y l).val := by
  obtain ⟨R,hR⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hr (v : V) : P (R v) = v := LinearMap.congr_fun hR v
  let F : (V × LinearMap.ker P) →ₗ[ℂ] X := R.coprod (LinearMap.ker P).subtype
  have hf : Bijective F := by
    constructor
    · rintro ⟨v,x⟩ ⟨w,y⟩ h
      change R v + x.val = R w + y.val at h
      have he := congrArg P h
      simp only [map_add,hr,LinearMap.mem_ker.mp x.property,LinearMap.mem_ker.mp y.property,add_zero] at he
      subst w
      exact congrArg (Prod.mk v) (Subtype.ext (add_left_cancel h))
    · intro x
      have hmem : x - R (P x) ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker,map_sub,hr,sub_self]
      refine ⟨⟨P x,⟨_,hmem⟩⟩,?_⟩
      exact (add_comm _ _).trans (sub_add_cancel _ _)
  let E := (LinearEquiv.prodCongr (LinearEquiv.refl ℂ V) Y.equivFun.symm).trans
    (LinearEquiv.ofBijective F hf)
  refine ⟨E,?_,?_⟩
  · intro v c
    change P (R v + (Y.equivFun.symm c).val) = v
    rw [map_add,hr,LinearMap.mem_ker.mp (Y.equivFun.symm c).property,add_zero]
  · intro l
    change R 0 + (Y.equivFun.symm (Pi.single l 1)).val = (Y l).val
    rw [map_zero,zero_add]
    congr 1
    apply Y.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, Basis.equivFun_apply]
    ext i
    simp [Pi.single_apply, Basis.repr_self, Finsupp.single_apply,eq_comm]

theorem fixed_onto_realizes_projected_ordered_basis {H V L : Type*}
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ V]
    [Fintype L]
    (P : H →ₗ[ℂ] V) (hp : Surjective P) (old : Basis L ℂ H)
    (desired : L → V) (hd : Submodule.span ℂ (Set.range desired) = ⊤) :
    ∃ Y : Basis L ℂ H, ∀ j, P (Y j) = desired j := by
  classical
  let Q : H →ₗ[ℂ] V := old.constr ℂ desired
  have hq : Surjective Q := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨old j,old.constr_basis ℂ _ _⟩
  have hPQ : Module.finrank ℂ (LinearMap.ker P) = Module.finrank ℂ (LinearMap.ker Q) := by
    have h1 := P.finrank_range_add_finrank_ker
    have h2 := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top] at h1
    rw [LinearMap.range_eq_top.mpr hq,finrank_top] at h2
    omega
  let U := Module.finBasis ℂ (LinearMap.ker P)
  let V₀ := (Module.finBasis ℂ (LinearMap.ker Q)).reindex (finCongr hPQ.symm)
  obtain ⟨E,hE,_⟩ := ownerFrame_of_basis P hp U
  obtain ⟨F,hF,_⟩ := ownerFrame_of_basis Q hq V₀
  refine ⟨old.map (F.symm.trans E),?_⟩
  intro j
  let c := F.symm (old j)
  have h : F c = old j := F.apply_symm_apply _
  have h' : c.1 = desired j := by
    calc
      c.1 = Q (F (c.1,c.2)) := (hF _ _).symm
      _ = Q (old j) := congrArg Q h
      _ = desired j := old.constr_basis ℂ _ _
  change P (E c) = _
  exact (hE c.1 c.2).trans h'
end SixOneCommonOwnerChart
