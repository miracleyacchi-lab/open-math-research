import HigherInitialPureCore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.LowDeficit
open Module

/-- The §3 extension of each actual plane projection from ker P to an
isomorphism over the whole Y₀. No extension map is assumed given. -/
theorem higher_extend_actual_projection {K Y D V : Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : Y →ₗ[K] D) (H : Y →ₗ[K] V)
    (hd : finrank K Y = finrank K V)
    (hH : Function.Injective (H.comp (LinearMap.ker P).subtype)) :
    ∃ F : Y ≃ₗ[K] V, ∀ v, P v = 0 → H v = F v := by
  classical
  let m := LinearEquiv.ofFinrankEq Y V hd
  let g := m.symm.toLinearMap.comp (H.comp (LinearMap.ker P).subtype)
  have hg : Function.Injective g := m.symm.injective.comp hH
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective g hg)
  refine ⟨e.trans m, fun v hv => ?_⟩
  let x : LinearMap.ker P := ⟨v,hv⟩
  have hh : m.symm (H v) = e v := by
    simpa only [LinearEquiv.ofInjective_apply,g,LinearEquiv.coe_coe,LinearMap.comp_apply,Submodule.subtype_apply,x] using (he x)
  rw [LinearEquiv.trans_apply,←hh,m.apply_symm_apply]

/-- Applies the exact initial pure-kernel and surjectivity equalities to
the original projections, without supplying the F_i by hand. -/
theorem higher_initial_actual_core {K I Y D : Type*} {V : I → Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (H : ∀ i, Y →ₗ[K] V i) (P : Y →ₗ[K] D)
    (hP : Function.Surjective P)
    (hd : ∀ i, finrank K Y = finrank K (V i))
    (hH : ∀ i, Function.Injective ((H i).comp (LinearMap.ker P).subtype)) :
    ∃ F : ∀ i, Y ≃ₗ[K] V i,
      Function.Surjective (fun pair : (I → Y) × Y =>
        ((fun i => F i (pair.1 i) + H i pair.2), P pair.2)) ∧
      ∀ (ys : I → Y) (v : Y), ((∀ i, F i (ys i) + H i v = 0) ∧ P v=0) ↔
        (P v=0 ∧ ∀ i, ys i = -v) := by
  classical
  choose F hF using fun i => higher_extend_actual_projection P (H i) (hd i) (hH i)
  exact ⟨F,higher_initial_core_surjective F H P hP,
    fun ys v => higher_initial_pure_kernel_iff F H P (fun v hv i => hF i v hv) ys v⟩

#print axioms higher_extend_actual_projection
#print axioms higher_initial_actual_core
end RectangularH3.LowDeficit
