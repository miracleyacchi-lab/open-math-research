import ElevenJointChartRealization

namespace RectangularH3.ElevenCore

variable {A V : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup V] [Module ℂ V]

/-- Adapted coordinates identify an injectively parametrized marked
plane with the first summand and its quotient with the second. -/
theorem adapted_chart_coordinates
    (f : A →ₗ[ℂ] V) (hf : Function.Injective f) :
    ∃ P : V →ₗ[ℂ] A,
      P.comp f = LinearMap.id := by
  classical
  let S := f.range
  let e : A ≃ₗ[ℂ] S := LinearEquiv.ofInjective f hf
  obtain ⟨T,hT⟩ := Submodule.exists_isCompl S
  let p : V →ₗ[ℂ] S := Submodule.linearProjOfIsCompl S T hT
  refine ⟨e.symm.toLinearMap.comp p, ?_⟩
  ext a
  have ha : p (f a) = e a := by
    change p ((e a : S) : V) = e a
    simp [p]
  change e.symm (p (f a)) = a
  rw [ha]
  simp

theorem adapted_chart_base
    (f : A →ₗ[ℂ] V) (P : V →ₗ[ℂ] A)
    (hP : P.comp f = LinearMap.id) :
    P.comp f = LinearMap.id ∧ f.range.mkQ.comp f = 0 := by
  refine ⟨hP, ?_⟩
  ext a
  exact Submodule.Quotient.mk_eq_zero.mpr ⟨a,rfl⟩

/-- The numerator variation in adapted coordinates is precisely the
quotient-valued marked-row differential. -/
theorem adapted_chart_numerator
    (f G : A →ₗ[ℂ] V) (t : ℂ) :
    f.range.mkQ.comp (f + t • G) = t • (f.range.mkQ.comp G) := by
  ext a
  have hz : f.range.mkQ (f a) = 0 :=
    Submodule.Quotient.mk_eq_zero.mpr ⟨a,rfl⟩
  simp [LinearMap.comp_apply, map_add, map_smul, hz]

#print axioms adapted_chart_coordinates
#print axioms adapted_chart_numerator

end RectangularH3.ElevenCore
