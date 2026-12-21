import HigherRetainedNormalTarget1139

namespace RectangularH3.LowDeficit
open LinearMap Matrix Module

universe u v w

/-- The private-row basis changes in HIGHER §3 are allowed retained
domain gauges. They act on the private horizontal summand alone,
preserve each marked domain, and fix the shared crossed cells
pointwise. In particular the common normal kernel is unchanged.
No new condition is imposed on the scalar cell values. -/
theorem higher_retained_private_gauge1159
    {J : Type u} {S : Type v} {W : Type w}
    [AddCommGroup W] [Module ℂ W]
    (actual target : (J → ℂ) →ₗ[ℂ] W)
    (scalar : (S → ℂ) →ₗ[ℂ] W)
    (ha : Function.Injective actual) (ht : Function.Injective target)
    (hr : LinearMap.range target = LinearMap.range actual) :
    ∃ g : ((J → ℂ) × (S → ℂ)) ≃ₗ[ℂ] ((J → ℂ) × (S → ℂ)),
      (∀ v : S → ℂ, g (0,v) = (0,v)) ∧
      (∀ u v, actual (g (u,v)).1 + scalar (g (u,v)).2 = target u + scalar v) ∧
      LinearMap.range (actual.coprod scalar) = LinearMap.range (target.coprod scalar) := by
  let e := ((LinearEquiv.ofInjective target ht).trans
    (LinearEquiv.ofEq _ _ hr)).trans (LinearEquiv.ofInjective actual ha).symm
  have he (x : J → ℂ) : actual (e x) = target x := by
    unfold e
    simp only [LinearEquiv.trans_apply]
    have h := (LinearEquiv.ofInjective actual ha).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hr) ((LinearEquiv.ofInjective target ht) x))
    exact congrArg Subtype.val h
  refine ⟨e.prodCongr (LinearEquiv.refl ℂ (S → ℂ)),fun v => ?_,fun u v => ?_,?_⟩
  · change (e 0,v) = (0,v)
    rw [map_zero]
  · change actual (e u) + scalar v = _
    rw [he]
  · rw [LinearMap.range_coprod,LinearMap.range_coprod,hr]

#print axioms higher_retained_private_gauge1159
end RectangularH3.LowDeficit
