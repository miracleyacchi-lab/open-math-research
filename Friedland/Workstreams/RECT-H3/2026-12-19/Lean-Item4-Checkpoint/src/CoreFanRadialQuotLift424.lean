import CoreFanContactArcUpper407

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

/-- Lift any tested bilinear form on the *marked radial quotient* to
a linear family of ambient covectors which vanish on the radial
space and have exactly that prescribed readout. -/
theorem lift_contact_quotient_form424
    {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    (R S : Submodule ℂ V) (f : P →ₗ[ℂ] Module.Dual ℂ (S.map R.mkQ)) :
    ∃ L : P →ₗ[ℂ] Module.Dual ℂ V,
      (∀ p (r : R), L p (r:V)=0) ∧
      ∀ p (s : S), L p (s:V)=f p ⟨R.mkQ s.val,Submodule.mem_map_of_mem s.property⟩ := by
  let D := (S.map R.mkQ).subtype.dualMap
  have hD : Function.Surjective D :=
    LinearMap.dualMap_surjective_of_injective (S.map R.mkQ).injective_subtype
  obtain ⟨L,hL⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  refine ⟨R.mkQ.dualMap.comp (L.comp f),?_ ,?_⟩
  · intro p r
    change L (f p) (R.mkQ r.val)=0
    have h : r.val∈ker R.mkQ := by rw [Submodule.ker_mkQ]; exact r.property
    rw [LinearMap.mem_ker.mp h,map_zero]
  · intro p s
    let t : S.map R.mkQ := ⟨R.mkQ s.val,Submodule.mem_map_of_mem s.property⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun hL (f p)) t
    exact h

#print axioms lift_contact_quotient_form424
end
end RectangularH3.FortyEight.SmallWide
