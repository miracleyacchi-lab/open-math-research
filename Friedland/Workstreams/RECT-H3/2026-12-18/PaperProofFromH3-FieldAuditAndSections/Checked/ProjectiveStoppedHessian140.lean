import ProjectiveNonfullContactSpan139

/-! The local change of a genuine conormal in the same ambient tangent
coordinates. Its right-hand side annihilates the actual restricted Hessian
radical; both velocity choices can be zero at the stopped marker. -/
namespace RectangularH3.Projective
open LinearMap Module
noncomputable section

variable {K U C : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

def stoppedHorizontal140 (D : C →ₗ[K] Module.Dual K U) : Submodule K U :=
  (LinearMap.range D).dualCoannihilator

def restrictedHessian140 (D : C →ₗ[K] Module.Dual K U) (H : U →ₗ[K] Module.Dual K U) :
    stoppedHorizontal140 D →ₗ[K] Module.Dual K (stoppedHorizontal140 D) :=
  (stoppedHorizontal140 D).subtype.dualMap.comp (H.comp (stoppedHorizontal140 D).subtype)

omit [FiniteDimensional K C] in
theorem restrictedHessian_image140 (D : C →ₗ[K] Module.Dual K U)
    (H : U →ₗ[K] Module.Dual K U) (hSym : ∀ u v, H u v = H v u) :
    LinearMap.range (restrictedHessian140 D H) =
      (LinearMap.ker (restrictedHessian140 D H)).dualAnnihilator := by
  let H₀ := restrictedHessian140 D H
  have ha : (LinearMap.range H₀).dualCoannihilator = LinearMap.ker H₀ := by
    ext u
    rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
    constructor
    · intro hu
      apply LinearMap.ext
      intro v
      have hv := hu (H₀ v) (LinearMap.mem_range_self H₀ v)
      change H u v = 0
      change H v u = 0 at hv
      exact (hSym u v).trans hv
    · intro hu φ hφ
      obtain ⟨v,rfl⟩ := hφ
      have h := DFunLike.congr_fun hu v
      change H v u = 0
      change H u v = 0 at h
      exact (hSym v u).trans h
  change LinearMap.range H₀ = (LinearMap.ker H₀).dualAnnihilator
  rw [← ha, Subspace.dualCoannihilator_dualAnnihilator_eq]

omit [FiniteDimensional K C] in
theorem stopped_hessian_velocity_solve140 (D : C →ₗ[K] Module.Dual K U)
    (H : U →ₗ[K] Module.Dual K U) (hSym : ∀ u v, H u v = H v u)
    (rhs : Module.Dual K U)
    (hRad : ∀ u ∈ LinearMap.ker (restrictedHessian140 D H), rhs u = 0) :
    ∃ u : stoppedHorizontal140 D, ∃ v : C, H u + D v = rhs := by
  let H₀ := restrictedHessian140 D H
  let rhs₀ := rhs.comp (stoppedHorizontal140 D).subtype
  have hr : rhs₀ ∈ LinearMap.range H₀ := by
    rw [restrictedHessian_image140 D H hSym]
    exact (Submodule.mem_dualAnnihilator _).mpr hRad
  obtain ⟨u,hu⟩ := hr
  have hv : rhs - H u ∈ LinearMap.range D := by
    have hd : (stoppedHorizontal140 D).dualAnnihilator = LinearMap.range D :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [← hd]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro t ht
    let t₀ : stoppedHorizontal140 D := ⟨t,ht⟩
    have h := DFunLike.congr_fun hu t₀
    change H u t = rhs t at h
    rw [LinearMap.sub_apply,h,sub_self]
  obtain ⟨v,hv⟩ := hv
  refine ⟨u,v,?_⟩
  rw [hv]
  abel

omit [FiniteDimensional K U] [FiniteDimensional K C] in
theorem stopped_marker_zero_velocities140 (D : C →ₗ[K] Module.Dual K U)
    (H : U →ₗ[K] Module.Dual K U) :
    H (0 : stoppedHorizontal140 D) + D 0 = (0 : Module.Dual K U) := by
  simp

#print axioms stopped_hessian_velocity_solve140
end
end RectangularH3.Projective
