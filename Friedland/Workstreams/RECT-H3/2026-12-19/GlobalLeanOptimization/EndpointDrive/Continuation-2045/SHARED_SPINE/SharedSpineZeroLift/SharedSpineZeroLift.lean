import SharedSpineSelectedFlag

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct BigOperators

variable {C V X Y : Type*}
  [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Kernel of the complete sum of the moving-pair and radial arms:
every zero in the radial quotient has one and only one correcting
radial lift. Both sides use the very same unprojected moving arm A. -/
noncomputable def radial_zero_lift_equiv
    (R : Y →ₗ[ℂ] V) (hR : Function.Injective R) (A : X →ₗ[ℂ] V) :
    LinearMap.ker (A.coprod R) ≃ₗ[ℂ] LinearMap.ker ((LinearMap.range R).mkQ.comp A) := by
  let pr : LinearMap.ker (A.coprod R) →ₗ[ℂ] LinearMap.ker ((LinearMap.range R).mkQ.comp A) :=
    ((LinearMap.fst ℂ X Y).comp (LinearMap.ker (A.coprod R)).subtype).codRestrict _ (by
      intro z
      obtain ⟨⟨u,v⟩,hz⟩ := z
      change A u + R v = 0 at hz
      change (LinearMap.range R).mkQ (A u) = 0
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact ⟨-v, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩)
  apply LinearEquiv.ofBijective pr
  constructor
  · intro a b hab
    obtain ⟨⟨u,v⟩,ha⟩ := a
    obtain ⟨⟨u',v'⟩,hb⟩ := b
    have h : u=u' := congrArg Subtype.val hab
    subst u'
    change A u + R v = 0 at ha
    change A u + R v' = 0 at hb
    have hv : v=v' := hR (add_left_cancel (ha.trans hb.symm))
    subst v'
    rfl
  · rintro ⟨u,hu⟩
    change (LinearMap.range R).mkQ (A u) = 0 at hu
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
    refine ⟨⟨(u,-v), ?_⟩, rfl⟩
    change A u + R (-v) = 0
    rw [map_neg,hv,add_neg_cancel]

end RectangularH3.SharedSpine
