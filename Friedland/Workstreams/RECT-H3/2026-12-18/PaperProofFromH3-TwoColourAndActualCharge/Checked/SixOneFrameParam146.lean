import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! One product/GL coordinate frame parametrizes every onto quotient
map and every ordered frame of its kernel; no density assumption for a
chosen representative is needed. -/
namespace RectangularH3.FirstAxes.SixOne
open LinearMap Submodule
noncomputable section
variable {F U V B : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [AddCommGroup B] [Module F B]

theorem exact_frame_parameters (P : B →ₗ[F] V) (hP : Function.Surjective P)
    (Y : U ≃ₗ[F] LinearMap.ker P) :
    ∃ E : (U × V) ≃ₗ[F] B,
      (∀ u v,P (E (u,v))=v) ∧ (∀ u,E (u,0)=(Y u).val) := by
  obtain ⟨S,hS⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  let Y' : U →ₗ[F] B := (LinearMap.ker P).subtype.comp Y.toLinearMap
  let T : (U × V) →ₗ[F] B := Y'.coprod S
  have hS' (v : V) : P (S v)=v := DFunLike.congr_fun hS v
  have hY (u : U) : P (Y' u)=0 := (Y u).property
  have hT (u : U) (v : V) : P (T (u,v))=v := by
    change P (Y' u+S v)=v
    rw [map_add,hY,hS',zero_add]
  have hi : Function.Injective T := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ h
    have hv : v=v' := (hT u v).symm.trans ((congrArg P h).trans (hT u' v'))
    subst v'
    apply Prod.ext
    · apply Y.injective
      apply Subtype.ext
      change Y' u=Y' u'
      change Y' u+S v=Y' u'+S v at h
      exact add_right_cancel h
    · rfl
  have hs : Function.Surjective T := by
    intro b
    let k : LinearMap.ker P :=
      ⟨b-S (P b),LinearMap.mem_ker.mpr (by rw [map_sub,hS',sub_self])⟩
    refine ⟨(Y.symm k,P b),?_⟩
    change (Y (Y.symm k)).val+S (P b)=b
    rw [Y.apply_symm_apply]
    exact sub_add_cancel b (S (P b))
  let E := LinearEquiv.ofBijective T ⟨hi,hs⟩
  refine ⟨E,hT,fun u => ?_⟩
  change (Y u).val+S 0=(Y u).val
  rw [map_zero,add_zero]

/-- An exact frame witness comes from the open GL chart. Transporting any
component using this E keeps both its projection and kernel frame fixed. -/
theorem frame_projection_func
    (P : B→ₗ[F] V) (hP : Function.Surjective P) (Y : U ≃ₗ[F] LinearMap.ker P) :
    ∃ E : (U×V) ≃ₗ[F] B,
      P = (LinearMap.snd F U V).comp E.symm.toLinearMap ∧
      ∀ u, E (u,0)=(Y u).val := by
  obtain ⟨E,hP',hY⟩ := exact_frame_parameters P hP Y
  refine ⟨E,?_ ,hY⟩
  apply LinearMap.ext
  intro b
  obtain ⟨⟨u,v⟩,rfl⟩ := E.surjective b
  change P (E (u,v)) = (E.symm (E (u,v))).2
  rw [E.symm_apply_apply]
  exact hP' u v

#print axioms exact_frame_parameters
#print axioms frame_projection_func
end
end RectangularH3.FirstAxes.SixOne
