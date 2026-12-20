import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace RectangularH3.SharedSpine
open Module

theorem product_of_contains_first
    {K U V : Type} [Field K] [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (P : Submodule K (U × V)) (h : ∀ u : U, (u,0) ∈ P) :
    P = (⊤ : Submodule K U).prod (P.map (LinearMap.snd K U V)) := by
  ext x
  rcases x with ⟨u,v⟩
  constructor
  · intro hx
    exact ⟨Submodule.mem_top, ⟨(u,v),hx,rfl⟩⟩
  · rintro ⟨_,⟨⟨u',v'⟩,hx,hv⟩⟩
    change v' = v at hv
    subst v'
    have hz : (0,v) ∈ P := by simpa using P.sub_mem hx (h u')
    simpa using P.add_mem (h u) hz

noncomputable def product_projection_equiv
    {K U V : Type} [Field K] [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (P : Submodule K (U × V)) (h : ∀ u : U, (u,0) ∈ P) :
    P ≃ₗ[K] U × (P.map (LinearMap.snd K U V)) where
  toFun x := ⟨x.val.1, ⟨x.val.2,⟨x.val,x.property,rfl⟩⟩⟩
  invFun x := ⟨(x.1,x.2.val), by
    exact le_of_eq (product_of_contains_first P h).symm ⟨Submodule.mem_top, x.2.property⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projected_plane_finrank
    {K U V : Type} [Field K] [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (P : Submodule K (U × V)) (h : ∀ u : U, (u,0) ∈ P) :
    finrank K (P.map (LinearMap.snd K U V)) = finrank K P - finrank K U := by
  have hp := (product_projection_equiv P h).finrank_eq
  rw [Module.finrank_prod] at hp
  omega
#print axioms projected_plane_finrank
end RectangularH3.SharedSpine
