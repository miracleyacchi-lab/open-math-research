import PaperLiftPreimage78
import Mathlib.LinearAlgebra.Prod

/-! A range of at most the top dimension, projecting onto the top, has
no hidden bottom vector. This is the invariant behind the Schur row. -/
namespace RectangularH3.Paper
open Module
variable {K U V X : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup X] [Module K X]

theorem rank_bounded_projection83 (T : X →ₗ[K] (U × V))
    (hSurj : Function.Surjective ((LinearMap.fst K U V).comp T))
    (hRank : finrank K (LinearMap.range T) ≤ finrank K U) :
    ∀ x, (T x).1=0 → T x=0 := by
  let A := (LinearMap.fst K U V).comp T.range.subtype
  have hA : Function.Surjective A := by
    intro u
    obtain ⟨x,hx⟩ := hSurj u
    exact ⟨⟨T x,LinearMap.mem_range_self T x⟩,hx⟩
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA,finrank_top] at h
  have hk : finrank K (LinearMap.ker A)=0 := by omega
  have hb : LinearMap.ker A=⊥ := Submodule.finrank_eq_zero.mp hk
  intro x hx
  let v : LinearMap.range T := ⟨T x,LinearMap.mem_range_self T x⟩
  have hv : v ∈ LinearMap.ker A := LinearMap.mem_ker.mpr hx
  rw [hb] at hv
  have hv0 : v=0 := by simpa only [Submodule.mem_bot] using hv
  exact congrArg Subtype.val hv0

#print axioms rank_bounded_projection83
end RectangularH3.Paper
