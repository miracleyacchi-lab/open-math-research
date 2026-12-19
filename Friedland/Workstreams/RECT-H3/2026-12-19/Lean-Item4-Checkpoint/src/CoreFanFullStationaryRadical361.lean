import CoreFanFullStationaryLinear355
import CoreFanMotionActualContact301

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

variable {P V W : Type*} [AddCommGroup P] [Module ℂ P]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An ambient form annihilating the checked actual bordered contact image
automatically meets the compatibility condition in the stationary Hessian
solve. This identifies the radical used by that solve with the actual
literal border, not a separate contact plane. -/
theorem stationary_radical_from_contact361
    (D : V →ₗ[ℂ] Module.Dual ℂ P)
    (H : V →ₗ[ℂ] Module.Dual ℂ V) (X : V →ₗ[ℂ] W)
    (φ : Module.Dual ℂ W) (hφ : φ ∈ (contactImage132 D H X).dualAnnihilator) :
    (LinearMap.ker D).subtype.dualMap (φ.comp X) ∈
      (LinearMap.ker (restrictedHessian355 D H)).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro u hu
  have hz : restrictedHessian355 D H u=0 := LinearMap.mem_ker.mp hu
  have hH (w : V) (hw : D w=0) : H u.val w=0 :=
    DFunLike.congr_fun hz ⟨w,LinearMap.mem_ker.mpr hw⟩
  obtain ⟨g,hg⟩ := (border_radical132 D H u.val).mpr
    ⟨LinearMap.mem_ker.mp u.property,hH⟩
  have hx : X u.val ∈ contactImage132 D H X := ⟨(u.val,g),hg,rfl⟩
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ hx

set_option maxHeartbeats 1000000 in
theorem stationary_radical_from_contact_sum361
    {I : Type*} {L : I → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module ℂ (L i)]
    (D : (i : I) → L i →ₗ[ℂ] Module.Dual ℂ P)
    (H : (i : I) → L i →ₗ[ℂ] Module.Dual ℂ (L i))
    (X : (i : I) → L i →ₗ[ℂ] W)
    (φ : Module.Dual ℂ W)
    (hφ : φ ∈ (⨆ i, contactImage132 (D i) (H i) (X i)).dualAnnihilator) :
    ∀ i, (LinearMap.ker (D i)).subtype.dualMap (φ.comp (X i)) ∈
      (LinearMap.ker (restrictedHessian355 (D i) (H i))).dualAnnihilator := by
  intro i
  exact stationary_radical_from_contact361 (D i) (H i) (X i) φ
    ((Submodule.dualAnnihilator_anti (le_iSup (fun j => contactImage132 (D j) (H j) (X j)) i)) hφ)

/-- The inequality s≥2 is exactly the gate needed to choose a second
direction in the original contact intersection, even if the marked form is zero. -/
theorem stationary_second_form361 [FiniteDimensional ℂ P]
    (K : Submodule ℂ P) (F : P) (hs : 2 ≤ finrank ℂ K) :
    ∃ G ∈ K, G ∉ Submodule.span ℂ ({F} : Set P) := by
  by_contra! h
  have hle : K ≤ Submodule.span ℂ ({F} : Set P) := fun x hx => h x hx
  have hf := Submodule.finrank_mono hle
  by_cases hF : F=0
  · rw [hF,Submodule.span_zero_singleton,finrank_bot] at hf
    omega
  · rw [finrank_span_singleton hF] at hf
    omega

#print axioms stationary_second_form361
#print axioms stationary_radical_from_contact361
#print axioms stationary_radical_from_contact_sum361
end
end RectangularH3.FortyEight.SmallWide
