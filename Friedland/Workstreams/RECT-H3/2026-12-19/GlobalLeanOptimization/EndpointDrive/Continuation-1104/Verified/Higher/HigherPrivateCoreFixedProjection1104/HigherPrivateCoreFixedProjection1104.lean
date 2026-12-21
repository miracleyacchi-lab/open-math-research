import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

namespace RectangularH3.LowDeficit
open Module LinearMap

variable {Y D W : Type*}
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- HIGHER §3, true private planes over one fixed residual projection.
The plane is not replaced by independent coordinates in D: the map from
the original Y₀ to its prescribed image really projects by the same P₀. -/
theorem higher_private_core_fixed_projection1104
    (P₀ : Y →ₗ[ℂ] D) (π : W →ₗ[ℂ] D) (B : Submodule ℂ W)
    (hP : Function.Surjective P₀) (hB : Function.Surjective (π.comp B.subtype))
    (hdim : finrank ℂ Y = finrank ℂ B) :
    ∃ F : Y →ₗ[ℂ] W, Function.Injective F ∧ LinearMap.range F = B ∧ π.comp F = P₀ := by
  let Q := π.comp B.subtype
  have hP' := LinearMap.range_eq_top.mpr hP
  have hQ' : LinearMap.range Q = ⊤ := LinearMap.range_eq_top.mpr hB
  obtain ⟨sP,hsP⟩ := P₀.exists_rightInverse_of_surjective hP'
  obtain ⟨sQ,hsQ⟩ := Q.exists_rightInverse_of_surjective hQ'
  have hp (d : D) : P₀ (sP d) = d := LinearMap.congr_fun hsP d
  have hq (d : D) : Q (sQ d) = d := LinearMap.congr_fun hsQ d
  have h₁ := P₀.finrank_range_add_finrank_ker
  have h₂ := Q.finrank_range_add_finrank_ker
  rw [hP',finrank_top] at h₁
  rw [hQ',finrank_top] at h₂
  let e : LinearMap.ker P₀ ≃ₗ[ℂ] LinearMap.ker Q :=
    LinearEquiv.ofFinrankEq _ _ (by omega)
  let kP : Y →ₗ[ℂ] LinearMap.ker P₀ :=
    (LinearMap.id - sP.comp P₀).codRestrict (LinearMap.ker P₀) (by
      intro y
      change P₀ (y-sP (P₀ y)) = 0
      rw [map_sub,hp,sub_self])
  let F : Y →ₗ[ℂ] B := (LinearMap.ker Q).subtype.comp (e.toLinearMap.comp kP) + sQ.comp P₀
  have hproj (y : Y) : Q (F y) = P₀ y := by
    change Q ((e (kP y)).val + sQ (P₀ y)) = P₀ y
    rw [map_add, hq, show Q (e (kP y)).val = 0 from (e (kP y)).property, zero_add]
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have hz : F y = 0 := hy
    have hyP : P₀ y = 0 := by rw [← hproj y,hz,map_zero]
    have hk : (kP y).val = y := by
      change y-sP (P₀ y) = y
      rw [hyP,map_zero,sub_zero]
    change (e (kP y)).val + sQ (P₀ y) = 0 at hz
    rw [hyP,map_zero,add_zero] at hz
    have hzero : e (kP y) = e 0 := by
      apply Subtype.ext
      simpa only [map_zero,Submodule.coe_zero] using hz
    rw [e.injective hzero] at hk
    exact hk.symm
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  refine ⟨B.subtype.comp F,B.injective_subtype.comp hi,?_,?_⟩
  · rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,Submodule.map_top,Submodule.range_subtype]
  · apply LinearMap.ext
    intro y
    exact hproj y

/-- HIGHER §3's two initial block isomorphisms agree literally on
the actual common kernel of P₀, rather than only taking the same image. -/
theorem higher_private_initial_block_extend1104
    (P₀ : Y →ₗ[ℂ] D) (H : Y →ₗ[ℂ] W)
    (hdim : finrank ℂ Y = finrank ℂ W)
    (hH : Function.Injective (H.comp (LinearMap.ker P₀).subtype)) :
    ∃ F : Y ≃ₗ[ℂ] W, ∀ y : Y, P₀ y = 0 → F y = H y := by
  let e₀ : Y ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ hdim
  let A := (e₀.symm.toLinearMap.comp H).comp (LinearMap.ker P₀).subtype
  have hA : Function.Injective A := e₀.symm.injective.comp hH
  let e₁ := LinearEquiv.ofInjective A hA
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq e₁
  refine ⟨g.trans e₀,fun y hy => ?_⟩
  have he := hg (⟨y,hy⟩ : LinearMap.ker P₀)
  have he' : e₀.symm (H y) = g y := he
  exact (congrArg e₀ he').symm.trans (e₀.apply_symm_apply _)

#print axioms higher_private_core_fixed_projection1104
#print axioms higher_private_initial_block_extend1104
end RectangularH3.LowDeficit
