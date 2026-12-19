import CoreFanCoflag285

/-! Transport the vertical dual coflag back to the literal dual space.
The source contact equations are exactly the annihilator equations of
the original span enlarged by the image of the actual tangent map. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section
variable {K A V : Type*} [Field K]
  [AddCommGroup A] [Module K A]
  [AddCommGroup V] [Module K V]

theorem fan_actual_contact_coflag_image287 (S : Submodule K V) (F : A →ₗ[K] V) :
    (LinearMap.ker (fanContactRestriction285 S F)).map S.dualAnnihilator.subtype =
      (S ⊔ LinearMap.range F).dualAnnihilator := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    change ∀ x ∈ S ⊔ LinearMap.range F, u.val x = 0
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rcases hw with ⟨a, rfl⟩
    have hu' : fanContactRestriction285 S F u = 0 := hu
    have hF : u.val (F a) = 0 := by
      rw [← fan_contact_restrict_apply285 S F u a, hu']
      rfl
    rw [map_add, (Submodule.mem_dualAnnihilator _).mp u.property v hv, hF, add_zero]
  · intro hz
    have hz' := (Submodule.mem_dualAnnihilator _).mp hz
    have hs : z ∈ S.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun x hx => hz' x ((show S ≤ S ⊔ LinearMap.range F from le_sup_left) hx)
    refine ⟨⟨z, hs⟩, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    rw [fan_contact_restrict_apply285]
    exact hz' (F a) ((show LinearMap.range F ≤ S ⊔ LinearMap.range F from le_sup_right) ⟨a, rfl⟩)

#print axioms fan_actual_contact_coflag_image287
end
end RectangularH3.FortyEight.SmallWide
